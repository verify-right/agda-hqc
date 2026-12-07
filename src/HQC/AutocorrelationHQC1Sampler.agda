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
