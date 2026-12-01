{-# OPTIONS --safe --without-K #-}
module HQC.LocatedDecoder where

open import HQC.Byte
open import HQC.Field using (Distinct; isZero-nonzero)
import HQC.ReedSolomon as RS
open RS using (_⊞_; eval)
private module R = RS.L
import HQC.SyndromeDecoder as S
open S using (correctSymbol; oddTerms; powers; numerators)
import HQC.Forney as Fny
import HQC.BMLocator as BM
import HQC.Evaluator as E
open import HQC.TruncatedSeries using (sample; advance)
open import HQC.PolynomialAction using (at)
open import HQC.ErrorSupport
open import HQC.Moments using (weight)
open import HQC.SymbolDistance using (distance; wt-diff; zero-checks; moment-horner; root-at; one-power)
open import HQC.OneError using (drop-zip; drop-zero)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; s≤s; z≤n; s≤s⁻¹)
import Data.Nat.Properties as N
open import Data.Bool.Base using (false; true)
open import Data.Fin.Base as F using (Fin)
import Data.Fin.Properties as FP
open import Data.Vec.Base as V using (Vec; []; _∷_; _∷ʳ_; zipWith; replicate; lookup; tabulate; toList; padRight; head; tail)
import Data.Vec.Properties as VP
open import Data.List.Base as L using (List; []; _∷_)
import Data.Empty
open import Data.Product.Base using (proj₁; proj₂; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; _≗_; refl; sym; trans; cong; cong₂; subst)

private
  zero-eval : ∀ n x → eval (replicate n 0𝔽) x ≡ 0𝔽
  zero-eval zero x = refl
  zero-eval (suc n) x rewrite zero-eval n x | R.zeroʳ x = refl

  pad-eval : ∀ {s t} (le : s ≤ t) (p : Vec Byte s) x → eval (padRight le 0𝔽 p) x ≡ eval p x
  pad-eval {t = t} le [] x = zero-eval t x
  pad-eval (s≤s le) (a ∷ p) x = cong (λ v → a ⊕ (x ⊗ v)) (pad-eval le p x)

  at-zero : ∀ n j → at (replicate n 0𝔽) j ≡ 0𝔽
  at-zero zero j = refl
  at-zero (suc n) zero = refl
  at-zero (suc n) (suc j) = at-zero n j

  at-pad : ∀ {s t} (le : s ≤ t) (p : Vec Byte s) → at (padRight le 0𝔽 p) ≗ at p
  at-pad {t = t} le [] j = at-zero t j
  at-pad (s≤s le) (a ∷ p) zero = refl
  at-pad (s≤s le) (a ∷ p) (suc j) = at-pad le p j

  odd-zero : ∀ n flag → oddTerms flag (replicate n 0𝔽) ≡ replicate n 0𝔽
  odd-zero zero flag = refl
  odd-zero (suc n) false = cong (0𝔽 ∷_) (odd-zero n true)
  odd-zero (suc n) true = cong (0𝔽 ∷_) (odd-zero n false)

  odd-pad : ∀ {s t} flag (le : s ≤ t) (p : Vec Byte s) → oddTerms flag (padRight le 0𝔽 p) ≡ padRight le 0𝔽 (oddTerms flag p)
  odd-pad {t = t} flag le [] = odd-zero t flag
  odd-pad false (s≤s le) (a ∷ p) = cong (0𝔽 ∷_) (odd-pad true le p)
  odd-pad true (s≤s le) (a ∷ p) = cong (a ∷_) (odd-pad false le p)

  unzip-pad : ∀ {s t} (le : s ≤ t) (p : Vec Byte s) → tabulate {n = t} (λ i → at p (F.toℕ i)) ≡ padRight le 0𝔽 p
  unzip-pad {t = zero} le [] = refl
  unzip-pad {t = suc t} le [] = cong (0𝔽 ∷_) (unzip-pad {t = t} z≤n [])
  unzip-pad (s≤s le) (a ∷ p) = cong (a ∷_) (unzip-pad le p)

  head-factor : ∀ {s} b (p : Vec Byte (suc s)) → head (Fny.factor b p) ≡ head p
  head-factor b (a ∷ p) = R.+-identityʳ a

  head-locator : ∀ {s} (bs : Vec Byte s) → head (Fny.locator bs) ≡ 1𝔽
  head-locator [] = refl
  head-locator (b ∷ bs) = trans (head-factor b (Fny.locator bs)) (head-locator bs)

  head-z : ∀ {s} (bs es : Vec Byte s) → head (Fny.numerator bs es) ≡ 1𝔽
  head-z [] [] = refl
  head-z (b ∷ bs) (e ∷ es) with Fny.numerator bs es | head-z bs es
  ... | a ∷ p | eq = trans (R.+-identityʳ (a ⊕ 0𝔽)) (trans (R.+-identityʳ a) eq)

  sequence : ∀ {p} (y : ℕ → Byte) j (f : Fin p → Byte) →
    (∀ i → f i ≡ y (advance i j)) → toList (tabulate f) ≡ sample y j p
  sequence {zero} y j f eq = refl
  sequence {suc p} y j f eq = cong₂ L._∷_ (eq F.zero) (sequence y (suc j) (λ i → f (F.suc i)) (λ i → eq (F.suc i)))

  clock : ∀ {n} (i : Fin n) j → advance i j ≡ F.toℕ i + j
  clock F.zero j = refl
  clock (F.suc i) j = trans (clock i (suc j)) (N.+-suc (F.toℕ i) j)

  -- Pointwise equations let us change the polynomial lengths without
  -- comparing proofs of length arithmetic.
  by-values : ∀ {s t} (a z o : Vec Byte (suc s)) (b q h : Vec Byte (suc t)) β v →
    let x = inverse β in eval a x ≡ eval b x → eval z x ≡ eval q x → eval o x ≡ eval h x →
    correctSymbol a z o β v ≡ correctSymbol b q h β v
  by-values a z o b q h β v es ez eo rewrite es with isZero (eval b (inverse β))
  ... | false = refl
  ... | true = cong (v ⊕_) (cong₂ _⊗_ ez (cong inverse eo))

  cancel : ∀ {n} (w : Vec Byte n) → w ⊞ replicate n 0𝔽 ≡ w
  cancel [] = refl
  cancel (a ∷ w) = cong₂ _∷_ (R.+-identityʳ a) (cancel w)

module Code (t k : ℕ) where
  open S.Code t k using (n; p; roots; syndromes; decode; repair; by-branches; error-response)
  grid = powers n 1𝔽

  module At (ds : Distinct grid) (nz : ∀ i → lookup grid i ≢ 0𝔽) where
    module Pattern {s} {e : Vec Byte n} {bs es : Vec Byte s} (sel : Support grid e bs es) (fit : s ≤ t) where
      ss = toList (tabulate (syndromes e))
      sig = S.locator t ss
      l = Fny.locator bs
      z = Fny.numerator bs es
      π = s≤s fit

      LocatorCorrect = sig ≡ padRight π 0𝔽 l

      private
        samples : ss ≡ sample (E.checks bs es) 0 p
        samples = sequence (E.checks bs es) 0 (syndromes e) row
          where
          row : ∀ i → syndromes e i ≡ E.checks bs es (advance i 0)
          row i = trans (cong (eval e) (trans (cong (lookup roots) (sym (FP.fromℕ<-toℕ i (FP.toℕ<n i)))) (root-at j (FP.toℕ<n i))))
            (trans (sym (R.*-identityˡ v)) (trans (cong (_⊗ v) (sym (one-power (suc j))))
            (trans (sym (moment-horner e 1𝔽 (suc j))) (trans (support-moment sel (suc j))
              (cong (E.checks bs es) (sym (trans (clock i 0) (N.+-identityʳ j))))))))
            where
            j = F.toℕ i
            v = eval e (HQC.Moments._^_ α (suc j))

        evaluator : LocatorCorrect → 1𝔽 ∷ numerators (tail sig) ss L.[] ≡ padRight π 0𝔽 z
        evaluator ls rewrite ls | samples with l | head-locator bs | z | head-z bs es | at-pad π l | E.numerators-correct bs es
        ... | a ∷ cs | refl | b ∷ zs | refl | agree | correct =
          cong (1𝔽 ∷_) (trans (correct (padRight fit 0𝔽 cs) agree t) (unzip-pad fit zs))

        symbol : LocatorCorrect → ∀ j → correctSymbol sig (1𝔽 ∷ numerators (tail sig) ss L.[]) (oddTerms false sig)
                                                (lookup grid j) (lookup e j) ≡ 0𝔽
        symbol ls j = trans (by-values sig (1𝔽 ∷ numerators (tail sig) ss L.[]) (oddTerms false sig) l z (oddTerms false l) β v
          (trans (cong (λ w → eval w x) ls) (pad-eval π l x))
          (trans (cong (λ w → eval w x) (evaluator ls)) (pad-eval π z x))
          (trans (cong (λ w → eval (oddTerms false w) x) ls)
            (trans (cong (λ w → eval w x) (odd-pad false π l)) (pad-eval π (oddTerms false l) x)))) (local (site sel ds j))
          where
          β = lookup grid j
          v = lookup e j
          x = inverse β
          local : Site β v bs es → correctSymbol l z (oddTerms false l) β v ≡ 0𝔽
          local (present i pos val) = trans (cong (λ b → correctSymbol l z (oddTerms false l) b v) (sym pos))
            (trans (Fny.forney bs es i (distinct sel ds) (λ eq → nz j (trans (sym pos) eq)) v)
                   (trans (cong (v ⊕_) val) (R.-‿inverseʳ v)))
          local (absent ez no-site) with isZero (eval l x) in test
          ... | false = ez
          ... | true = Data.Empty.⊥-elim (Fny.off-support bs β (nz j) no-site (HQC.Field.isZero-sound (eval l x) test))

        clean : (∀ i → syndromes e i ≡ 0𝔽) → RS.drop p e ≡ replicate k 0𝔽
        clean van = trans (cong (RS.drop p) (zero-checks e p ds nz
          (N.≤-trans (support-weight sel) (N.≤-trans fit (N.m≤m+n t t))) van)) (drop-zero p k)

        repaired : LocatorCorrect → repair (RS.drop p e) ss sig ≡ replicate k 0𝔽
        repaired ls = trans (drop-zip p f grid e) (trans (cong (RS.drop p) cleared) (drop-zero p k))
          where
          f = correctSymbol sig (1𝔽 ∷ numerators (tail sig) ss L.[]) (oddTerms false sig)
          cleared : zipWith f grid e ≡ replicate n 0𝔽
          cleared = trans (sym (VP.tabulate∘lookup (zipWith f grid e)))
            (trans (VP.tabulate-cong {f = lookup (zipWith f grid e)} {g = lookup (replicate n 0𝔽)}
              (λ j → trans (VP.lookup-zipWith f j grid e) (trans (symbol ls j) (sym (VP.lookup-replicate j 0𝔽)))))
              (VP.tabulate∘lookup (replicate n 0𝔽)))

      located : ∀ g → (∀ i → eval (g ∷ʳ 1𝔽) (lookup roots i) ≡ 0𝔽) →
        LocatorCorrect → ∀ m → decode (RS.encode g m ⊞ e) ≡ m
      located g root ls m = trans (error-response g root m e)
        (trans (cong (m ⊞_) (by-branches e (replicate k 0𝔽) clean (repaired ls))) (cancel m))


      solve-locator : (∀ i → lookup es i ≢ 0𝔽) → LocatorCorrect
      solve-locator active = trans (cong (S.locator t) samples)
        (BM.Pattern.locator-correct bs es (distinct sel ds) (restrict sel (_≢ 0𝔽) nz) active t fit)

    correct-errors : ∀ g → (∀ i → eval (g ∷ʳ 1𝔽) (lookup roots i) ≡ 0𝔽) →
      ∀ m e → weight e ≤ t → decode (RS.encode g m ⊞ e) ≡ m
    correct-errors g root m e fit with support grid e
    ... | bs , es , sel = P.located g root (P.solve-locator (all-active sel refl)) m
      where module P = Pattern sel fit

    decode-radius : ∀ g → (∀ i → eval (g ∷ʳ 1𝔽) (lookup roots i) ≡ 0𝔽) →
      ∀ w m → distance w (RS.encode g m) ≤ t → decode w ≡ m
    decode-radius g root w m fit = trans (cong decode (sym (undo w c)))
      (correct-errors g root m (w ⊞ c) (subst (_≤ t) (sym (wt-diff w c)) fit))
      where
      c = RS.encode g m
      undo : ∀ {n} (w c : Vec Byte n) → c ⊞ (w ⊞ c) ≡ w
      undo [] [] = refl
      undo (a ∷ u) (b ∷ v) = cong₂ _∷_ (trans (cong (b ⊕_) (R.+-comm a b))
        (trans (sym (R.+-assoc b b a)) (trans (cong (_⊕ a) (R.-‿inverseʳ b)) (R.+-identityˡ a)))) (undo u v)
