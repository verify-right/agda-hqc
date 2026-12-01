{-# OPTIONS --safe --without-K #-}
module HQC.BMLocator where

open import HQC.Byte
open import HQC.Field using (Distinct; ring)
open import HQC.BMRecurrence using (reciprocal; window; weight≤length)
open import HQC.BMRegisters using (prefix; Beyond; at-prefix; realise; pair)
import HQC.BMInvariant as BM
open import HQC.KeyEquation using (recurrence-roots)
open import HQC.PolynomialAction using (at; shift; Stream)
open import HQC.Moments using (moment)
open import HQC.TruncatedSeries using (conv; unit; delay; on-sum; on-delay; by-unit; sample)
open import HQC.Evaluator using (checks; input; key-equation)
import HQC.Forney as Fny
import HQC.SyndromeDecoder as S
import HQC.ReedSolomon as RS
import Polynomial.Newton ring as Newton
private module R = RS.L
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s; s≤s⁻¹)
import Data.Nat.Properties as N
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_; lookup; head; tail; padRight; replicate)
import Data.Vec.Properties as VP
open import Data.Fin.Base as F using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; _≗_; refl; sym; trans; cong; cong₂)

private
  beyond : ∀ {n} (p : Vec Byte n) → Beyond n (at p)
  beyond [] j h = refl
  beyond (a ∷ p) (suc j) (s≤s h) = beyond p j h

  constant : ∀ {n} (xs : Vec Byte n) → head (Fny.locator xs) ≡ 1𝔽
  constant [] = refl
  constant (b ∷ xs) with Fny.locator xs | constant xs
  ... | a ∷ p | h = trans (R.+-identityʳ a) h

  high-zero : ∀ {s} (xs es : Vec Byte s) j → conv (Fny.locator xs) (checks xs es) (s + j) ≡ 0𝔽
  high-zero {s} xs es j = trans (sym right) (trans (sym (on-sum l unit (delay y) k)) (trans (key-equation xs es k)
    (trans (by-unit z k) (beyond z k bound))))
    where
    l = Fny.locator xs
    z = Fny.numerator xs es
    y = checks xs es
    k = suc (s + j)
    bound = s≤s (N.m≤m+n s j)
    right : conv l unit k ⊕ conv l (delay y) k ≡ conv l y (s + j)
    right = trans (cong₂ _⊕_ (trans (by-unit l k) (beyond l k bound)) (on-delay l y k)) (R.+-identityˡ _)

  reverse-injective : ∀ {s} (p q : Vec Byte s) → reciprocal p ≡ reciprocal q → p ≡ q
  reverse-injective [] [] eq = refl
  reverse-injective (a ∷ p) (b ∷ q) eq = cong₂ _∷_ (VP.∷ʳ-injectiveʳ (reciprocal p) (reciprocal q) eq)
    (reverse-injective p q (VP.∷ʳ-injectiveˡ (reciprocal p) (reciprocal q) eq))

  last-term : ℕ → Byte → Byte → Byte
  last-term zero a x = a
  last-term (suc s) a x = x ⊗ last-term s a x

  eval-snoc : ∀ {s} (p : Vec Byte s) a x → RS.eval (p ∷ʳ a) x ≡ RS.eval p x ⊕ last-term s a x
  eval-snoc [] a x rewrite R.zeroʳ x | R.+-identityʳ a | R.+-identityˡ a = refl
  eval-snoc {suc s} (b ∷ p) a x rewrite eval-snoc p a x | R.distribˡ x (RS.eval p x) (last-term s a x) = sym (R.+-assoc b _ _)

  cancel-right : ∀ a b h → a ⊕ h ≡ b ⊕ h → a ≡ b
  cancel-right a b h eq = trans (sym (twice a)) (trans (cong (_⊕ h) eq) (twice b))
    where
    twice : ∀ z → (z ⊕ h) ⊕ h ≡ z
    twice z = trans (R.+-assoc z h h) (trans (cong (z ⊕_) (R.-‿inverseʳ h)) (R.+-identityʳ z))

  vec-eq : ∀ {s} (p q : Vec Byte s) → (∀ i → lookup p i ≡ lookup q i) → p ≡ q
  vec-eq [] [] eq = refl
  vec-eq (a ∷ p) (b ∷ q) eq = cong₂ _∷_ (eq F.zero) (vec-eq p q (λ i → eq (F.suc i)))

  padded : ∀ {s t} (le : s ≤ t) f → Beyond s f → prefix t f ≡ padRight le 0𝔽 (prefix s f)
  padded {zero} {zero} le f b = refl
  padded {zero} {suc t} le f b = cong₂ _∷_ (b 0 z≤n) (padded {zero} {t} z≤n (λ i → f (suc i)) (λ i _ → b (suc i) z≤n))
  padded (s≤s le) f b = cong (f 0 ∷_) (padded le (λ i → f (suc i)) (λ i h → b (suc i) (s≤s h)))

module Pattern {s} (xs es : Vec Byte s) (ds : Distinct xs) (nz : ∀ i → lookup xs i ≢ 0𝔽)
               (active : ∀ i → lookup es i ≢ 0𝔽) where
  private
    y = checks xs es
    roots : ∀ (p : Vec Byte (suc s)) → (∀ j → j < s → conv p y (s + j) ≡ 0𝔽) → ∀ i → RS.eval (reciprocal p) (lookup xs i) ≡ 0𝔽
    roots p van i = recurrence-roots (reciprocal p) xs es ds nz s (weight≤length es)
      (λ j lt → trans (shift (reciprocal p) (moment xs es) j) (trans (sym (window p y j)) (van j lt))) i (active i)

  -- Monic reciprocal polynomials with these s distinct roots are unique.
  -- Newton reconstruction only needs the s coefficients below the monic term.
  identify : ∀ (p : Vec Byte (suc s)) → head p ≡ 1𝔽 →
    (∀ j → j < s → conv p y (s + j) ≡ 0𝔽) → p ≡ Fny.locator xs
  identify p norm van = same p (Fny.locator xs) (trans norm (sym (constant xs))) (roots p van)
    (roots (Fny.locator xs) (λ j _ → high-zero xs es j))
    where
    same : ∀ (u v : Vec Byte (suc s)) → head u ≡ head v →
      (∀ i → RS.eval (reciprocal u) (lookup xs i) ≡ 0𝔽) →
      (∀ i → RS.eval (reciprocal v) (lookup xs i) ≡ 0𝔽) → u ≡ v
    same (a ∷ u) (.a ∷ v) refl ru rv = cong (a ∷_) (reverse-injective u v (vec-eq U V equal))
      where
      U = reciprocal u
      V = reciprocal v
      eq : ∀ i → RS.eval U (lookup xs i) ≡ RS.eval V (lookup xs i)
      eq i = cancel-right _ _ (last-term s a x) (trans (sym (eval-snoc U a x)) (trans (ru i) (trans (sym (rv i)) (eval-snoc V a x))))
        where x = lookup xs i
      vals = λ i → RS.eval U (lookup xs i)
      left = Newton.recover xs (RS.units xs ds) vals U (λ _ → refl)
      right = Newton.recover xs (RS.units xs ds) vals V eq
      equal = λ i → trans (sym (left i)) (right i)

  locator-correct : ∀ t (cap : s ≤ t) →
    S.locator t (sample y 0 (t + t)) ≡ padRight (s≤s cap) 0𝔽 (Fny.locator xs)
  locator-correct t cap with BM.Sequence.solve xs es ds nz t cap (t + t)
  ... | BM.Sequence.solution d f c eq = trans eq (trans (padded (s≤s cap) f small-degree)
    (cong (padRight (s≤s cap) 0𝔽) (identify p (BM.Sequence.Connection.norm c) rows)))
    where
    module I = BM.Sequence xs es ds nz
    p = prefix (suc s) f
    small-degree : Beyond (suc s) f
    small-degree j h = I.Connection.degree c j (N.≤-trans (s≤s (I.Connection.small c)) h)
    rows : ∀ j → j < s → conv p y (s + j) ≡ 0𝔽
    rows j lt = trans (realise (suc s) f small-degree y _) (I.Connection.zeros-before c _
      (N.≤-trans (I.Connection.small c) (N.m≤m+n s j))
      (N.≤-trans (N.+-monoʳ-< s lt) (N.+-mono-≤ cap cap)))
