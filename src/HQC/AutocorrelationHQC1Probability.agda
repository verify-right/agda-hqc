{-# OPTIONS --safe --without-K #-}
module HQC.AutocorrelationHQC1Probability where

open import Data.Nat.Base using (_*_; _^_; _<_)
open import Data.Nat.Primality using (prime?)
open import Data.Nat.Combinatorics using (_C_)
import Data.Nat.Properties as N
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import HQC.AutocorrelationProbability using (module Division)
open import HQC.AutocorrelationHQC1 using (module Actual; scaled-count)

module P = Division 17667 (from-yes (prime? 17669)) 66 17601 25 refl (from-yes (67 N.<? 17669))

reorder : ∀ a b → (2 * a) * b ≡ a * (2 * b)
reorder = solve-∀

numeric : P.D.all-shifts-count * (2 * (2 ^ 128)) < (17669 C 67)
numeric = subst (λ z → z < (17669 C 67)) (reorder Actual.all-shifts-count (2 ^ 128)) scaled-count

module Certified = P.Certified (2 * (2 ^ 128)) numeric

-- The single-key probability multiplied by 2·2^128 is less than one.
-- The key is uniform on the weight-67 shell.
open Certified public using (scaled-valid)

open import HQC.AutocorrelationProbability using (module CertifiedPair)
module PairBase = CertifiedPair 17667 (from-yes (prime? 17669)) 66 17601 25 refl (from-yes (67 N.<? 17669))
module PairCertificate = PairBase.WithCertificate (2 ^ 128) numeric
