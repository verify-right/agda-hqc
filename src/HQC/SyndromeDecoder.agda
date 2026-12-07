{-# OPTIONS --safe --without-K #-}
module HQC.SyndromeDecoder where

open import HQC.Byte
import HQC.ReedSolomon as RS
import HQC.Field
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<ᵇ_)
import Data.Nat.Properties as N
open import Data.List.Base as List using (List; []; _∷_)
open import Data.Vec.Base as V using (Vec; []; _∷_; tail; truncate; zipWith; map; lookup; replicate; tabulate)
import Data.Vec.Properties as VP
open import Data.Fin.Base as F using (Fin)
import Data.Fin.Properties as FP
open import Relation.Nullary.Decidable using (yes; no)
import Relation.Binary.PropositionalEquality as E
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Empty using (⊥; ⊥-elim)

-- First position is alpha^0. The first syndrome uses alpha^1.
orbit : ∀ n → Byte → Byte → Vec Byte n
orbit zero β s = []
orbit (suc n) β s = s ∷ orbit n β (β ⊗ s)

powers : ∀ n → Byte → Vec Byte n
powers n = orbit n α

inner : ∀ {n} → Vec Byte n → List Byte → Byte
inner [] ys = 0𝔽
inner (a ∷ as) [] = 0𝔽
inner (a ∷ as) (b ∷ bs) = (a ⊗ b) ⊕ inner as bs

shift : ∀ {t} → Vec Byte (suc t) → Vec Byte (suc t)
shift {t} v = 0𝔽 ∷ truncate (N.n≤1+n t) v

-- saved is the suitably shifted previous locator. sd tracks its formal
-- degree even when a coefficient above t has fallen off the vector.
run : ∀ {t} → List Byte → List Byte → Vec Byte (suc t) → ℕ →
      Vec Byte (suc t) → ℕ → Byte → Vec Byte (suc t)
run [] hist sig deg saved sd old = sig
run {t} (s ∷ ss) hist sig deg saved sd old with s ⊕ inner (tail sig) hist
... | d with isZero d
...   | true = run ss (s ∷ hist) sig deg (shift saved) (suc sd) old
...   | false =
  let q = d ⊗ inverse old
      next = zipWith (λ a b → a ⊕ (q ⊗ b)) sig saved
  in promote next
  where
  promote : Vec Byte (suc t) → Vec Byte (suc t)
  promote next with deg <ᵇ sd
  ... | true = run ss (s ∷ hist) next sd (shift sig) (suc deg) d
  ... | false = run ss (s ∷ hist) next deg (shift saved) (suc sd) old

locator : ∀ t → List Byte → Vec Byte (suc t)
locator t synd = run synd [] start 0 (shift start) 1 1𝔽
  where
  start = 1𝔽 ∷ replicate t 0𝔽

-- z = sigma + X (S sigma mod X^t), low coefficients first.
numeratorCoeffs : ∀ {t k} → Vec Byte t → Vec Byte k → List Byte → List Byte → Vec Byte k
numeratorCoeffs full [] ss hist = []
numeratorCoeffs full (a ∷ as) [] hist = a ∷ numeratorCoeffs full as [] (0𝔽 ∷ hist)
numeratorCoeffs full (a ∷ as) (s ∷ ss) hist =
  (a ⊕ (s ⊕ inner full hist)) ∷ numeratorCoeffs full as ss (s ∷ hist)

numerators : ∀ {t} → Vec Byte t → List Byte → List Byte → Vec Byte t
numerators full = numeratorCoeffs full full

oddTerms : ∀ {t} → Bool → Vec Byte t → Vec Byte t
oddTerms b [] = []
oddTerms false (a ∷ as) = 0𝔽 ∷ oddTerms true as
oddTerms true  (a ∷ as) = a ∷ oddTerms false as


correctSymbol : ∀ {t} → Vec Byte (suc t) → Vec Byte (suc t) → Vec Byte (suc t) → Byte → Byte → Byte
correctSymbol sig z odd β v with isZero (RS.eval sig (inverse β))
... | false = v
... | true = v ⊕ (RS.eval z (inverse β) ⊗ inverse (RS.eval odd (inverse β)))

module Code (t k : ℕ) where
  p = t + t
  n = p + k
  roots = powers p α

  syndromes : Vec Byte n → Fin p → Byte
  syndromes w i = RS.eval w (lookup roots i)

  private
    allZero : ∀ {b} → Vec Byte b → Bool
    allZero [] = true
    allZero (v ∷ vs) with isZero v
    ... | true = allZero vs
    ... | false = false

    allZero-tabulate : ∀ {b} (f : Fin b → Byte) → (∀ i → f i ≡ 0𝔽) → allZero (tabulate f) ≡ true
    allZero-tabulate {zero} f pf = refl
    allZero-tabulate {suc b} f pf rewrite pf F.zero = allZero-tabulate (λ j → f (F.suc j)) (λ j → pf (F.suc j))

  repair : Vec Byte k → List Byte → Vec Byte (suc t) → Vec Byte k
  repair msg ss sig =
    let z = 1𝔽 ∷ numerators (tail sig) ss []
        odd = oddTerms false sig
    in zipWith (correctSymbol sig z odd) (RS.drop p (powers n 1𝔽)) msg

  choose : Vec Byte k → Vec Byte p → Vec Byte k
  choose msg synd with allZero synd
  ... | true = msg
  ... | false = repair msg (V.toList synd) (locator t (V.toList synd))


  decode : Vec Byte n → Vec Byte k
  decode w = choose (RS.drop p w) (tabulate (syndromes w))

  private
    allZero-sound : ∀ {b} (v : Vec Byte b) → allZero v ≡ true → ∀ i → lookup v i ≡ 0𝔽
    allZero-sound (a ∷ as) h F.zero with isZero a in test
    ... | true = HQC.Field.isZero-sound a test
    ... | false with h
    ...   | ()
    allZero-sound (a ∷ as) h (F.suc i) with isZero a
    ... | true = allZero-sound as h i
    ... | false with h
    ...   | ()

  -- If the syndrome vector is not identically zero, choose runs repair.
  choose-nonzero : ∀ msg synd →
    ((∀ i → lookup synd i ≡ 0𝔽) → ⊥) →
    choose msg synd ≡ repair msg (V.toList synd) (locator t (V.toList synd))
  choose-nonzero msg synd nonzero with allZero synd in test
  ... | true = ⊥-elim (nonzero (allZero-sound synd test))
  ... | false = refl

  by-branches : ∀ w out →
    ((∀ i → syndromes w i ≡ 0𝔽) → RS.drop p w ≡ out) →
    (let ss = V.toList (tabulate (syndromes w)) in repair (RS.drop p w) ss (locator t ss) ≡ out) →
    decode w ≡ out
  by-branches w out clean corrected with allZero (tabulate (syndromes w)) in test
  ... | true = clean (λ i → E.trans (E.sym (VP.lookup∘tabulate (syndromes w) i)) (allZero-sound (tabulate (syndromes w)) test i))
  ... | false = corrected

  zero-syndrome : ∀ w → (∀ i → syndromes w i ≡ 0𝔽) → decode w ≡ RS.drop p w
  zero-syndrome w h rewrite allZero-tabulate (syndromes w) h = refl

  roundtrip : (g : Vec Byte p) → (∀ i → RS.eval (g V.∷ʳ 1𝔽) (lookup roots i) ≡ 0𝔽) →
              ∀ m → decode (RS.encode g m) ≡ m
  roundtrip g root m rewrite zero-syndrome (RS.encode g m)
    (λ i → RS.code-root g m (lookup roots i) (root i)) = RS.systematic g m

  private
    open RS using (_⊞_)
    module R = RS.L

    add-symbol : ∀ (sig z odd : Vec Byte (suc t)) β a v →
      correctSymbol sig z odd β (a ⊕ v) ≡ a ⊕ correctSymbol sig z odd β v
    add-symbol sig z odd β a v with isZero (RS.eval sig (inverse β))
    ... | false = refl
    ... | true = R.+-assoc a v _

    add-corrections : ∀ {b} (sig z odd : Vec Byte (suc t)) (pos a v : Vec Byte b) →
      zipWith (correctSymbol sig z odd) pos (a ⊞ v) ≡ a ⊞ zipWith (correctSymbol sig z odd) pos v
    add-corrections sig z odd [] [] [] = refl
    add-corrections sig z odd (β ∷ pos) (a ∷ as) (v ∷ vs) =
      E.cong₂ _∷_ (add-symbol sig z odd β a v) (add-corrections sig z odd pos as vs)

    choose-add : ∀ a v ss → choose (a ⊞ v) ss ≡ a ⊞ choose v ss
    choose-add a v ss with allZero ss
    ... | true = refl
    ... | false = add-corrections sig (1𝔽 ∷ numerators (tail sig) (V.toList ss) []) (oddTerms false sig)
        (RS.drop p (powers n 1𝔽)) a v
      where sig = locator t (V.toList ss)

    drop-add : ∀ b {l} (u v : Vec Byte (b + l)) → RS.drop b (u ⊞ v) ≡ RS.drop b u ⊞ RS.drop b v
    drop-add zero u v = refl
    drop-add (suc b) (x ∷ u) (y ∷ v) = drop-add b u v

  -- Both the zero-syndrome branch and the BM/Forney branch commute with
  -- translation by a zero-syndrome word, even beyond the decoding radius.
  translate : ∀ c e → (∀ i → syndromes c i ≡ 0𝔽) → decode (c ⊞ e) ≡ RS.drop p c ⊞ decode e
  translate c e van = E.trans (E.cong₂ choose (drop-add p c e)
    (VP.tabulate-cong {f = syndromes (c ⊞ e)} {g = syndromes e} λ i →
      E.trans (RS.eval-add c e (lookup roots i)) (E.trans (E.cong (_⊕ syndromes e i) (van i))
        (R.+-identityˡ (syndromes e i))))) (choose-add (RS.drop p c) (RS.drop p e) (tabulate (syndromes e)))

  error-response : ∀ g → (∀ i → RS.eval (g V.∷ʳ 1𝔽) (lookup roots i) ≡ 0𝔽) →
    ∀ m e → decode (RS.encode g m ⊞ e) ≡ m ⊞ decode e
  error-response g root m e = E.trans
    (translate (RS.encode g m) e (λ i → RS.code-root g m (lookup roots i) (root i)))
    (E.cong (_⊞ decode e) (RS.systematic g m))
