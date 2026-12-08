{-# OPTIONS --safe --without-K #-}
-- Two coordinates, one selected region, one fixed-weight flip.
module HQC.FinalNoiseRegionExample where

open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Bool.Base using (Bool; false; _∧_; if_then_else_)
import Data.Nat.Properties as N
import Probability.Weights N.+-*-commutativeSemiring as W
import Probability.Colours
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.FixedWeight using (Vector; weight; count; vectors)
import HQC.FinalNoiseRegionColour as Colour

owner : Fin 2 → Fin 2
owner zero = suc zero
owner (suc zero) = zero

base : Vector 2
base _ = false

module J = Colour.Disjoint.Joint owner base (λ _ → 1)

-- Exactly one of the two single-flip errors hits the selected coordinate.
count-one : count (λ v → (weight v ≡ᵇ 1) ∧ J.event v) (vectors 2) ≡ 1
count-one = refl

-- The profile formula computes the same count.
profile-one : Probability.FixedWeight.total (λ κ →
  if (W.sum κ ≡ᵇ 1) ∧ J.outcome κ then
    Probability.Colours.prod (λ i → Probability.FixedWeight.choose (Probability.Colours.size (Colour.Disjoint.colour owner base) i) (κ i))
  else 0) J.E.profiles ≡ 1
profile-one = Relation.Binary.PropositionalEquality.trans (Relation.Binary.PropositionalEquality.sym (J.exact 1)) count-one
