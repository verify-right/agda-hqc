{-# OPTIONS --safe --without-K #-}
-- Counting admissible pivot words after excluding one output fibre.
module HQC.Model2PivotCount where

open import Data.Nat.Base using (ℕ; _+_; _∸_; _≤_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; not; _∧_)
open import Data.List.Base using (List)
open import Relation.Binary.PropositionalEquality using (_≡_; subst)
open import Probability.FixedWeight using (count; count-split)
open import Probability.IncidenceSelection using (count-mono)

-- If excluded wrong words lie in a single fibre with at most A words,
-- at least L ∸ A wrong words remain. No distribution or independence is used.
admissible : ∀ {X : Set} (xs : List X) (wrong excluded fibre : X → Bool) (L A : ℕ) →
  L ≤ count wrong xs →
  (∀ x → (excluded x ∧ wrong x) ≡ true → fibre x ≡ true) →
  count fibre xs ≤ A →
  L ∸ A ≤ count (λ x → not (excluded x) ∧ wrong x) xs
admissible xs wrong excluded fibre L A lower included upper =
  N.m≤n+o⇒m∸n≤o L A (N.≤-trans lower
    (N.≤-trans (N.≤-reflexive (count-split excluded wrong xs))
      (N.+-monoˡ-≤ _ (N.≤-trans (count-mono _ _ xs included) upper))))
