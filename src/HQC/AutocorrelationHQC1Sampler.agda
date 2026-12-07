{-# OPTIONS --safe --without-K #-}
module HQC.AutocorrelationHQC1Sampler where

open import Data.Nat.Base using (_^_)
open import Data.Nat.Primality using (prime?)
import Data.Nat.Properties as N
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (refl)
open import HQC.AutocorrelationHQC1 using (scaled-count)
import HQC.AutocorrelationSampler as A

module Cycle = A 17667 (from-yes (prime? 17669))
module Division = Cycle.DivisionSampler 66 17601 25 refl (from-yes (67 N.<? 17669))
module Sampler = Division.Sampler 949 16767881 9335 refl
module Certified = Sampler.Certified (2 ^ 128) scaled-count

-- For any finite fuel, successful sampler outputs with a high-overlap key
-- occupy less than a 2^-128 fraction of the candidate streams.
-- Exhaustion is not counted in this event.
open Certified public using (bound)

open import Data.Nat.Base using (ℕ; _*_; _+_; _≤_)
open import Data.List.Base using ([]; _∷_)
open import Relation.Nullary.Decidable using (toWitness)
import Probability.RejectionSampling as RS
import HQC.KeygenSampler as KS

module Counts = RS.Counts KS.HQC1.N 17669 949
module Fuel (f : ℕ) (check : (2 ^ 128) * (67 + (67 + 0)) * KS.HQC1.ρ ^ f ≤ KS.HQC1.N ^ f) where
  module Combined = Certified.WithFuel (2 ^ 127) ((67 + (67 + 0)) * f)
    (Counts.exhausted ((67 + (67 + 0)) * f) 0 67 (67 ∷ [])) refl (KS.HQC1.fuel (2 ^ 128) f check)
  open Combined public using (combined)

-- With 2412 candidates, the sum of the successful bad-key count and
-- exhaustion count is below a 2^-127 fraction of candidate streams.
module Accounted = Fuel 18 (toWitness {a? = (2 ^ 128) * (67 + (67 + 0)) * KS.HQC1.ρ ^ 18 N.≤? KS.HQC1.N ^ 18} _)
open Accounted public using (combined)
