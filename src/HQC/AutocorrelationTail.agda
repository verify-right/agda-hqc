{-# OPTIONS --safe --without-K #-}
-- Fixed-weight high-autocorrelation counts by cyclic runs.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
open import Modular.Base using (modulus)
module HQC.AutocorrelationTail (k : ℕ) (prime : Prime (modulus k)) where

open import Data.Nat.Base using (_∸_; _≤ᵇ_; _≡ᵇ_; _*_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; false; T; if_then_else_)
open import Data.Fin.Base as F using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Probability.FixedWeight using (Vector; weight; vectors; count; total; upto; total-cong)
open import HQC.Runs (suc k) using (n; ends; autocorrelation; split)
open import HQC.PairLaw k prime using (ends-sum)
open import HQC.RunCount k using (Shape)

private
  true⇒T : ∀ {b} → b ≡ true → T b
  true⇒T refl = _

  correlation-minus : ∀ d (x : Vector n) → autocorrelation d x ≡ weight x ∸ ends d x
  correlation-minus d x = sym (trans (cong (_∸ ends d x) (split d x))
    (N.m+n∸n≡m (autocorrelation d x) (ends d x)))

-- The right side sums exact run-class counts; no output-coordinate
-- independence is used. It is an unnormalized finite count.
tail-by-runs : ∀ (d : Fin n) → d ≢ F.zero → ∀ W threshold →
  total (λ x → if weight x ≡ᵇ W then
    (if threshold ≤ᵇ autocorrelation d x then 1 else 0) else 0) (vectors n)
  ≡ upto (λ B → (if threshold ≤ᵇ (W ∸ B) then 1 else 0) * count (Shape W B) (vectors n)) n
tail-by-runs d d≢0 W threshold = trans (total-cong point (vectors n))
  (ends-sum d d≢0 W (λ B → if threshold ≤ᵇ (W ∸ B) then 1 else 0))
  where
  point : ∀ x → (if weight x ≡ᵇ W then
    (if threshold ≤ᵇ autocorrelation d x then 1 else 0) else 0) ≡
    (if weight x ≡ᵇ W then (if threshold ≤ᵇ (W ∸ ends d x) then 1 else 0) else 0)
  point x with weight x ≡ᵇ W in eq
  ... | false = refl
  ... | true = cong (λ z → if threshold ≤ᵇ z then 1 else 0)
    (trans (correlation-minus d x) (cong (_∸ ends d x) (N.≡ᵇ⇒≡ (weight x) W (true⇒T eq))))
