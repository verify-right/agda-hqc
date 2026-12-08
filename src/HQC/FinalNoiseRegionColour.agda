{-# OPTIONS --safe --without-K #-}
-- A concrete colouring for disjoint regions and their complement.
module HQC.FinalNoiseRegionColour where

open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base as F using (Fin; zero; suc; _↑ˡ_; _↑ʳ_; splitAt)
import Data.Fin.Properties as FP
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Probability.FixedWeight using (Vector)
open import Probability.Colours using (same; same-sound)
import Probability.PairOverlap as Pair
import HQC.FinalNoiseRegionEvents as Events

module Disjoint {n r : ℕ} (owner : Fin n → Fin (suc r)) (base : Vector n) where
  -- Owner zero is the complement; owner (suc j) is selected region j.
  region : Fin r → Vector n
  region j i = same (owner i) (suc j)

  -- A coordinate cannot belong to two different selected regions.
  disjoint : ∀ i j k → region j i ≡ true → region k i ≡ true → j ≡ k
  disjoint i j k x y = FP.suc-injective
    (trans (sym (same-sound (owner i) (suc j) x)) (same-sound (owner i) (suc k) y))

  colour : Fin n → Fin (suc r + suc r)
  colour i with base i
  ... | true = owner i ↑ˡ (suc r)
  ... | false = (suc r) ↑ʳ owner i

  merge : Fin r → Fin (suc r + suc r) → Fin 4
  merge j c with splitAt (suc r) c
  ... | inj₁ o = Pair.code (same o (suc j)) true
  ... | inj₂ o = Pair.code (same o (suc j)) false

  refines : ∀ j i → merge j (colour i) ≡ Pair.code (region j i) (base i)
  refines j i with base i
  ... | true rewrite FP.splitAt-↑ˡ (suc r) (owner i) (suc r) = refl
  ... | false rewrite FP.splitAt-↑ʳ (suc r) (suc r) (owner i) = refl

  module Joint (threshold : Fin r → ℕ) = Events.Joint colour base region merge refines threshold
