{-# OPTIONS --safe --without-K #-}
-- Explicit interpolation of the finite syndrome recurrence.
module HQC.BMBarycentric where

open import HQC.Byte
open import HQC.Field using (ring; Distinct; inverse-law)
open import HQC.Moments using (cancel-factor; moment; _^_)
open import HQC.KeyEquation using (apply; apply-moment; weigh)
open import HQC.BMRecurrence using (reciprocal; window)
open import HQC.BMReciprocal using (reciprocal-involutive; head-reciprocal)
open import HQC.PolynomialAction using (shift)
open import HQC.Evaluator using (checks)
open import HQC.TruncatedSeries using (conv)
import HQC.ReedSolomon as RS
private module R = RS.L
import Polynomial.Newton ring as Newton
import HQC.BMInterpolationWeights as W
open import Algebra.FiniteSums ring using (sum; sum-cong)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; map; head)
import Data.Vec.Properties as VP
import Data.Fin.Properties
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)

private
  open import Algebra.Solver.Ring.NaturalCoefficients.Default R.commutativeSemiring
    using (solve; _:*_; _:=_)

  moment-sum : ∀ {n} (xs es : Vec Byte n) j →
    moment xs es j ≡ sum n (λ i → lookup es i ⊗ (lookup xs i ^ j))
  moment-sum [] [] j = refl
  moment-sum (x ∷ xs) (e ∷ es) j = cong ((e ⊗ (x ^ j)) ⊕_) (moment-sum xs es j)

module Construction {t : ℕ} (xs es : Vec Byte (suc t)) (distinct : Distinct xs)
  (nonzero : ∀ i → lookup xs i ≢ 0𝔽) (active : ∀ i → lookup es i ≢ 0𝔽) where

  units = RS.units xs distinct
  module L = W.Leading xs units
  values : Fin (suc t) → Byte
  values i = L.weight i ⊗ inverse (lookup es i ⊗ lookup xs i)

  -- R is the interpolant with value 1/(eᵢ βᵢ dᵢ).
  Rpoly : Vec Byte (suc t)
  Rpoly = Newton.interpolate xs units values

  D : Byte
  D = RS.last Rpoly

  value : ∀ i → RS.eval Rpoly (lookup xs i) ≡ values i
  value = Newton.at-nodes xs units values

  -- D is the leading coefficient, expressed through cardinal weights.
  leading : sum (suc t) (λ i → values i ⊗ L.weight i) ≡ D
  leading = trans (sum-cong (suc t) _ _
      (λ i → cong (_⊗ L.weight i) (sym (value i))))
      (L.C.coefficient-sum Rpoly (F.fromℕ t))

  product-nonzero : ∀ i → lookup es i ⊗ lookup xs i ≢ 0𝔽
  product-nonzero i eq = active i (cancel-factor (lookup es i) (lookup xs i) (nonzero i) eq)

  -- When D is nonzero, scalar-normalizing R makes the leading term one.
  normalized : D ≢ 0𝔽 → Vec Byte (suc t)
  normalized _ = map (inverse D ⊗_) Rpoly

  normalized-monic : ∀ nz → RS.last (normalized nz) ≡ 1𝔽
  normalized-monic nz = trans (VP.lookup-map (F.fromℕ t) (inverse D ⊗_) Rpoly)
    (trans (R.*-comm (inverse D) D) (inverse-law D nz))

  private
    cancel-value : ∀ i → (lookup es i ⊗ values i) ⊗ lookup xs i ≡ L.weight i
    cancel-value i = trans
      (solve 4 (λ e x w v → (e :* (w :* v)) :* x := w :* ((e :* x) :* v)) refl
        (lookup es i) (lookup xs i) (L.weight i) (inverse (lookup es i ⊗ lookup xs i)))
      (trans (cong (L.weight i ⊗_) (inverse-law (lookup es i ⊗ lookup xs i) (product-nonzero i)))
        (R.*-identityʳ (L.weight i)))

    term : ∀ i j → ((lookup es i ⊗ RS.eval Rpoly (lookup xs i)) ⊗ (lookup xs i ^ suc j)) ≡
      (lookup xs i ^ j) ⊗ L.weight i
    term i j = trans (cong (λ z → (lookup es i ⊗ z) ⊗ (lookup xs i ^ suc j)) (value i))
      (trans (solve 4 (λ e v x u → (e :* v) :* (x :* u) := ((e :* v) :* x) :* u) refl
        (lookup es i) (values i) (lookup xs i) (lookup xs i ^ j))
        (trans (cong (_⊗ (lookup xs i ^ j)) (cancel-value i))
          (R.*-comm (L.weight i) (lookup xs i ^ j))))

  -- R has the required t forward recurrence rows even before normalization.
  recurrence : ∀ j → j < t → apply Rpoly (moment xs es) (suc j) ≡ 0𝔽
  recurrence j lt = trans (apply-moment Rpoly xs es (suc j))
    (trans (moment-sum xs (weigh (RS.eval Rpoly) xs es) (suc j))
      (trans (sum-cong (suc t) _ _ (λ i → trans
        (cong (_⊗ (lookup xs i ^ suc j)) (VP.lookup-zipWith (λ x e → e ⊗ RS.eval Rpoly x) i xs es))
        (term i j)))
        (trans (sum-cong (suc t) _ _ (λ i → cong (λ z → (lookup xs i ^ z) ⊗ L.weight i)
          (sym (Data.Fin.Properties.toℕ-fromℕ< lt)))) (L.lower (F.fromℕ< lt)))))

  private
    apply-scale : ∀ {n} a (p : Vec Byte n) f j →
      apply (map (a ⊗_) p) f j ≡ a ⊗ apply p f j
    apply-scale a [] f j = sym (R.zeroʳ a)
    apply-scale a (c ∷ cs) f j rewrite apply-scale a cs f (suc j) | R.*-assoc a c (f j) =
      sym (R.distribˡ a (c ⊗ f j) (apply cs f (suc j)))

  normalized-recurrence : ∀ nz j → j < t →
    apply (normalized nz) (moment xs es) (suc j) ≡ 0𝔽
  normalized-recurrence nz j lt = trans (apply-scale (inverse D) Rpoly (moment xs es) (suc j))
    (trans (cong (inverse D ⊗_) (recurrence j lt)) (R.zeroʳ (inverse D)))

  causal : D ≢ 0𝔽 → Vec Byte (suc t)
  causal nz = reciprocal (normalized nz)

  causal-normalized : ∀ nz → head (causal nz) ≡ 1𝔽
  causal-normalized nz = trans (head-reciprocal (normalized nz)) (normalized-monic nz)

  causal-recurrence : ∀ nz j → j < t →
    conv (causal nz) (checks xs es) (t + j) ≡ 0𝔽
  causal-recurrence nz j lt = trans (window (causal nz) (checks xs es) j)
    (trans (cong (λ p → apply p (checks xs es) j) (reciprocal-involutive (normalized nz)))
      (trans (sym (shift (normalized nz) (moment xs es) j)) (normalized-recurrence nz j lt)))
