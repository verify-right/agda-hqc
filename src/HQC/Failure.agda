{-# OPTIONS --safe --without-K #-}
-- Weighted failure mass over finitely many outcomes with natural-number
-- weights, with arbitrary dependence among the sampled inputs. A positive
-- total mass permits division on both sides. The mass of an event is the
-- weight Pr of agda-math's Probability.Counting.
module HQC.Failure where

open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Fin.Base as F using (Fin)
open import Data.Nat.Base using (ℕ; _≤_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)
open import Probability.Counting using (Pr; Pr-mono; nonneg)

mass : ∀ {n} → (Fin n → ℕ) → (Fin n → Bool) → ℕ
mass = Pr

mass-mono : ∀ {n} w (f b : Fin n → Bool) →
  (∀ i → b i ≡ false → f i ≡ false) → mass w f ≤ mass w b
mass-mono w f b h = Pr-mono (nonneg w) included
  where
  included : ∀ i → f i ≡ true → b i ≡ true
  included i fi with b i in bi
  ... | true = refl
  ... | false with () ← trans (sym fi) (h i bi)

failure-bound : ∀ {M : Set} {n} (equal : M → M → Bool) (same : ∀ m → equal m m ≡ true)
  (sent got : Fin n → M) (w : Fin n → ℕ) (bad : Fin n → Bool) →
  (∀ i → bad i ≡ false → got i ≡ sent i) →
  mass w (λ i → not (equal (got i) (sent i))) ≤ mass w bad
failure-bound equal same sent got w bad recovers = mass-mono w _ bad λ i good →
  cong not (trans (cong (λ m → equal m (sent i)) (recovers i good)) (same (sent i)))
