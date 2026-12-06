{-# OPTIONS --safe --without-K #-}
module HQC.BMRecurrence where

open import HQC.Byte
open import HQC.Field using (Distinct)
open import HQC.KeyEquation using (apply; apply-moment; weigh)
open import HQC.Moments using (moment; weight; moment-zero; positive-sparse-zero)
open import HQC.PolynomialAction using (Stream; shift)
open import HQC.TruncatedSeries using (conv; delay)
open import HQC.Evaluator using (checks)
import HQC.ReedSolomon as RS
private module R = RS.L
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_; lookup)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; _≗_; refl; sym; trans; cong)

-- Reversing coefficients converts a causal discrepancy to a forward
-- recurrence on the same window. The degree specifies the window's start.
reciprocal : ∀ {n} → Vec Byte n → Vec Byte n
reciprocal [] = []
reciprocal (c ∷ cs) = reciprocal cs ∷ʳ c

private
  snoc : ∀ {n} (p : Vec Byte n) c (y : Stream) j →
    apply (p ∷ʳ c) y j ≡ (c ⊗ y (n + j)) ⊕ apply p y j
  snoc [] c y j = refl
  snoc {suc n} (a ∷ p) c y j rewrite snoc p c y (suc j) | N.+-suc n j =
    trans (sym (R.+-assoc _ _ _)) (trans (cong (_⊕ apply p y (suc j)) (R.+-comm _ _)) (R.+-assoc _ _ _))

  empty-delay : ∀ y j → delay (conv [] y) j ≡ 0𝔽
  empty-delay y zero = refl
  empty-delay y (suc j) = refl

window : ∀ {d} (p : Vec Byte (suc d)) y j →
  conv p y (d + j) ≡ apply (reciprocal p) y j
window {zero} (a ∷ []) y j = cong ((a ⊗ y j) ⊕_) (empty-delay y j)
window {suc d} (a ∷ p) y j = trans (cong ((a ⊗ y (suc (d + j))) ⊕_) (window p y j))
  (sym (snoc (reciprocal p) a y j))

weight≤length : ∀ {n} (xs : Vec Byte n) → weight xs ≤ n
weight≤length [] = z≤n
weight≤length (x ∷ xs) with x ≟ 0𝔽
... | yes _ = N.m≤n⇒m≤1+n (weight≤length xs)
... | no _ = s≤s (weight≤length xs)

module Sequence {s} (xs es : Vec Byte s) (ds : Distinct xs) (nz : ∀ i → lookup xs i ≢ 0𝔽) where
  private
    spectrum : ∀ {d} (p : Vec Byte (suc d)) j →
      conv p (checks xs es) (d + j) ≡ moment xs (weigh (RS.eval (reciprocal p)) xs es) (suc j)
    spectrum p j = trans (window p (checks xs es) j)
      (trans (sym (shift (reciprocal p) (moment xs es) j)) (apply-moment (reciprocal p) xs es (suc j)))

  finite-recurrence : ∀ {d} (p : Vec Byte (suc d)) →
    (∀ j → j < s → conv p (checks xs es) (d + j) ≡ 0𝔽) →
    ∀ j → conv p (checks xs es) (d + j) ≡ 0𝔽
  finite-recurrence p van j = trans (spectrum p j)
    (trans (cong (λ v → moment xs v (suc j)) all-zero) (moment-zero xs (suc j)))
    where
    as = weigh (RS.eval (reciprocal p)) xs es
    all-zero = positive-sparse-zero xs as ds nz _ (weight≤length as) (λ i lt → trans (sym (spectrum p i)) (van i lt))
