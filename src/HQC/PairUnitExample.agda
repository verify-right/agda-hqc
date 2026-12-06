{-# OPTIONS --safe --without-K #-}
-- The nonzero unit 5 on a six-cycle has the same endpoint law as shift 1.
module HQC.PairUnitExample where

open import Data.Nat.Base using (_*_; _%_; _≡ᵇ_)
open import Data.Bool.Base using (_∧_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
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

-- Shifts 2 and 4 are not units modulo 6, but reversal still applies.
open import Data.Bool.Base using (_∨_)
open import Data.Fin.Base using (toℕ)
open import Probability.FixedWeight using (Vector)
open import HQC.Runs 5 using (autocorrelation)
open import HQC.AutocorrelationLaws 5 using (reverse-shift)

marked : Vector 6
marked i = (toℕ i ≡ᵇ 0) ∨ (toℕ i ≡ᵇ 2)

nonunit-count : autocorrelation (C.wrap 2) marked ≡ 1
nonunit-count = refl

nonunit-reversal : autocorrelation (C.neg (C.wrap 2)) marked ≡ 1
nonunit-reversal = trans (reverse-shift (C.wrap 2) marked) nonunit-count
