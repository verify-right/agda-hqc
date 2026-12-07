{-# OPTIONS --safe --without-K #-}
module HQC.AutocorrelationHQC1 where

open import Data.Nat.Base using (ℕ; _≤_; _<_; _*_; _^_)
open import Data.Nat.Combinatorics using (_C_)
open import Data.Nat.Primality using (prime?)
import Data.Nat.Properties as N
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (refl; sym; cong; subst)
open import HQC.AutocorrelationCertificate using (tail; certificate)
open import HQC.AutocorrelationTail 17667 (from-yes (prime? 17669))

module Actual = DivisionFree 66 17601 25 refl (from-yes (67 N.<? 17669))

-- Fixed-weight words with a nonzero shift of overlap at least 25.
count-bound : Actual.all-shifts-count ≤ 17668 * tail
count-bound = Actual.all-shifts-truncated-opaque 42 17627 refl refl

-- Compose a count bound with a checked arithmetic comparison without
-- reducing the count during elaboration.
private
  open import Data.Bool.Base using (T)
  open import Data.Nat.Base using (_<ᵇ_)

  combine : ∀ count shifts sum scale denominator → count ≤ shifts * sum →
    T (((2 * shifts * sum) * scale) <ᵇ denominator) →
    (2 * count) * scale < denominator
  combine count shifts sum scale denominator le cert = N.≤-<-trans upper
    (N.<ᵇ⇒< ((2 * shifts * sum) * scale) denominator cert)
    where
    upper : (2 * count) * scale ≤ (2 * shifts * sum) * scale
    upper = subst (λ z → (2 * count) * scale ≤ z * scale)
      (sym (N.*-assoc 2 shifts sum))
      (N.*-monoˡ-≤ scale (N.*-monoʳ-≤ 2 le))

-- Division-free comparison for the union bound over two keys.
scaled-count : (2 * Actual.all-shifts-count) * (2 ^ 128) < (17669 C 67)
scaled-count = combine Actual.all-shifts-count 17668 tail (2 ^ 128) (17669 C 67)
  count-bound certificate
