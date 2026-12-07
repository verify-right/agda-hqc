{-# OPTIONS --safe --without-K #-}
module HQC.ReedMullerBoundaryExample where

open import Data.Bool.Base using (true; _∧_)
open import Data.Fin.Base using (toℕ)
open import Data.Nat.Base using (_<ᵇ_)
import Data.Nat.Properties as N
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.FixedWeight using (Vector)
open import Probability.JointInclusion using (sub)
open import HQC.ReedMullerLowWeight using (boundary-contained; boundary-pair-intersection)

first32 : Vector 128
first32 i = toℕ i <ᵇ 32

first64 : Vector 128
first64 i = toℕ i <ᵇ 64

example : sub first32 first64 ≡ true
example = boundary-contained 1 first64 first32 refl N.≤-refl

intersection-example : ∀ i → first32 i ≡ (first32 i ∧ first64 i)
intersection-example = boundary-pair-intersection 1 first32 first64 first32
  refl N.≤-refl N.≤-refl refl
