{-# OPTIONS --safe --without-K #-}
module HQC.AntipodalExample where

open import Data.Nat.Base using (_≡ᵇ_)
open import Data.Fin.Base using (toℕ)
open import Data.Bool.Base using (_∨_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Probability.FixedWeight using (Vector)
import Fourier.CyclicGroup 5 as C
open import HQC.Runs 5 using (autocorrelation)
open import HQC.Antipodal 2 using (antipodal)

-- Positions 0 and 3 form one unordered antipodal pair on a six-cycle.
opposite : Vector 6
opposite i = (toℕ i ≡ᵇ 0) ∨ (toℕ i ≡ᵇ 3)

example : autocorrelation (C.wrap 3) opposite ≡ 2
example = antipodal opposite
