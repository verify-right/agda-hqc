{-# OPTIONS --safe --without-K #-}
module HQC.AutocorrelationHQC1WeightedSampler where

open import Data.Nat.Base using (ℕ; _*_; _+_; _≤_; _^_)
open import Data.Nat.Primality using (prime?)
import Data.Nat.Properties as N
open import Data.List.Base using ([]; _∷_)
open import Relation.Nullary.Decidable using (from-yes; toWitness)
open import Relation.Binary.PropositionalEquality using (refl)
open import HQC.AutocorrelationHQC1Weighted using (scaled-count)
import HQC.AutocorrelationSampler as A
import Probability.RejectionSampling as RS
import HQC.KeygenSampler as KS

module Cycle = A 17667 (from-yes (prime? 17669))
module Division = Cycle.DivisionSampler 66 17601 25 refl (from-yes (67 N.<? 17669))
module Sampler = Division.Sampler 949 16767881 9335 refl
module Certified = Sampler.Certified (2 ^ 133) scaled-count
open Certified public using (bound)

module Counts = RS.Counts KS.HQC1.N 17669 949
module Fuel (f : ℕ) (check : (2 ^ 133) * (67 + (67 + 0)) * KS.HQC1.ρ ^ f ≤ KS.HQC1.N ^ f) where
  module Combined = Certified.WithFuel (2 ^ 132) ((67 + (67 + 0)) * f)
    (Counts.exhausted ((67 + (67 + 0)) * f) 0 67 (67 ∷ [])) refl (KS.HQC1.fuel (2 ^ 133) f check)
  open Combined public using (combined)

-- The combined successful-exception and exhaustion event is below 2^-132.
module Accounted = Fuel 18 (toWitness {a? = (2 ^ 133) * (67 + (67 + 0)) * KS.HQC1.ρ ^ 18 N.≤? KS.HQC1.N ^ 18} _)
open Accounted public using (combined)
