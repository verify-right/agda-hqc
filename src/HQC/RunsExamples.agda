{-# OPTIONS --safe --without-K #-}
-- Checks of the run and autocorrelation statistics at n = 7, over all 128
-- words.
--
-- `cycle-runs`: the number of w-subsets of the n-cycle with b runs is
-- (n/b)·C(w − 1, b − 1)·C(n − w − 1, b − 1) for 1 ≤ w ≤ n − 1 and b ≥ 1
-- (`HQC.RunCount.run-count`); we check b·count = n·C(w − 1, b − 1)·C(n − w − 1, b − 1).
--
-- `multiplier`: for every d ≠ 0 and every weight w, A(d) has the same law as
-- A(1) on words of weight w. For prime n, i ↦ d·i permutes the coordinates
-- and maps A(1) to A(d) (`HQC.MultipliersPrime.prime-law`); this file checks
-- the consequence.
module HQC.RunsExamples where

open import Data.Nat.Base using (ℕ; _*_; _∸_; _≡ᵇ_)
open import Data.Bool.Base using (_∧_)
open import Data.List.Base using (List; map; upTo; _∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.FixedWeight using (weight; vectors; count; choose)
import Fourier.CyclicGroup 6 as Cyclic
open import HQC.Runs 6

-- Number of weight-w words with property p, for w = 1, …, 6.
private
  table : (ℕ → ℕ → ℕ) → List (List ℕ)
  table f = map (λ w → map (f w) (1 ∷ 2 ∷ 3 ∷ [])) (1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ [])

cycle-runs : table (λ w b → b * count (λ x → (weight x ≡ᵇ w) ∧ (runs x ≡ᵇ b)) (vectors 7))
           ≡ table (λ w b → 7 * choose (w ∸ 1) (b ∸ 1) * choose (7 ∸ w ∸ 1) (b ∸ 1))
cycle-runs = refl

-- Laws of A(d), d = 1, …, 6, on weight-3 words: each is the law of A(1).
multiplier : map (λ d → map (λ k → count (λ x → (weight x ≡ᵇ 3) ∧ (autocorrelation (Cyclic.wrap d) x ≡ᵇ k)) (vectors 7)) (upTo 4))
               (1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ [])
           ≡ map (λ _ → 7 ∷ 21 ∷ 7 ∷ 0 ∷ []) (1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ [])
multiplier = refl
