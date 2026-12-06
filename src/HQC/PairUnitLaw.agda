{-# OPTIONS --safe --without-K #-}
-- Endpoint laws for any invertible cyclic shift, including composite lengths.
-- Related: Sendrier and Vasseur, https://eprint.iacr.org/2020/1232,
-- Proposition 2, which assumes the shift is a unit.
open import Data.Nat.Base using (ℕ; suc)
module HQC.PairUnitLaw (k : ℕ) where

open import Data.Nat.Base using (_+_; _*_; _%_; _∸_; _≡ᵇ_)
open import Data.Bool.Base using (Bool; _∧_)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong)
open import Probability.FixedWeight using (weight; vectors; count; count-cong; choose)
import Fourier.CyclicGroup (suc k) as Cyclic
open import HQC.Runs (suc k) using (n; ends; ends-minus)
open import HQC.Multipliers (suc k) using (unit-law)
open import HQC.RunCount k using (Shape; run-count)

private
  test : ℕ → ℕ → ℕ → ℕ → Bool
  test W B w a = (w ≡ᵇ W) ∧ (w ∸ a ≡ᵇ B)

-- A supplied modular inverse is the exact unit condition; no primality
-- assumption is needed for transport of the endpoint distribution.
ends-unit-law : ∀ u v → (v * u) % n ≡ 1 % n → ∀ W B →
  count (λ x → (weight x ≡ᵇ W) ∧ (ends (Cyclic.wrap u) x ≡ᵇ B)) (vectors n) ≡ count (Shape W B) (vectors n)
ends-unit-law u v inverse W B = trans
  (count-cong (λ x → cong (λ e → (weight x ≡ᵇ W) ∧ (e ≡ᵇ B)) (ends-minus (Cyclic.wrap u) x)) (vectors n))
  (trans (unit-law u v inverse (test W B))
    (count-cong (λ x → cong (λ e → (weight x ≡ᵇ W) ∧ (e ≡ᵇ B)) (sym (ends-minus (Cyclic.wrap 1) x))) (vectors n)))

pair-unit-count : ∀ u v → (v * u) % n ≡ 1 % n → ∀ w r b → k ≡ w + r →
  suc b * count (λ x → (weight x ≡ᵇ suc w) ∧ (ends (Cyclic.wrap u) x ≡ᵇ suc b)) (vectors n) ≡
  n * (choose w b * choose r b)
pair-unit-count u v inverse w r b size = trans
  (cong (suc b *_) (ends-unit-law u v inverse (suc w) (suc b))) (run-count w r b size)
