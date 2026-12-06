{-# OPTIONS --safe --without-K #-}
-- The nonzero unit 5 on a six-cycle has the same endpoint law as shift 1.
module HQC.PairUnitExample where

open import Data.Nat.Base using (_*_; _%_; _≡ᵇ_)
open import Data.Bool.Base using (_∧_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.FixedWeight using (weight; vectors; count)
import Fourier.CyclicGroup 5 as C
open import HQC.Runs 5 using (ends)
open import HQC.PairUnitLaw 4 using (pair-unit-count)

inverse : (5 * 5) % 6 ≡ 1 % 6
inverse = refl

-- Exactly six weight-three words have one endpoint under the shift by 5.
example : count (λ x → (weight x ≡ᵇ 3) ∧ (ends (C.wrap 5) x ≡ᵇ 1)) (vectors 6) ≡ 6
example = refl

formula : 1 * count (λ x → (weight x ≡ᵇ 3) ∧ (ends (C.wrap 5) x ≡ᵇ 1)) (vectors 6) ≡ 6
formula = pair-unit-count 5 5 inverse 2 2 0 refl
