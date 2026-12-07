{-# OPTIONS --safe --without-K #-}
module HQC.AutocorrelationHQC1Weighted where

open import Data.Nat.Base using (ℕ; _≤_; _<_; _*_; _^_)
open import Data.Nat.Combinatorics using (_C_)
open import Data.Nat.Primality using (prime?)
import Data.Nat.Properties as N
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (T)
open import Data.Nat.Base using (_<ᵇ_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import HQC.AutocorrelationHQC1WeightedCertificate using (tail; certificate)
open import HQC.AutocorrelationHQC1 using (module Actual)
import HQC.AutocorrelationWeightedTail 17667 (from-yes (prime? 17669)) as A

module Bound = A.Bound 66 17601 25 32 refl (from-yes (67 N.<? 17669))

count-bound : 32 * Actual.all-shifts-count ≤ 17668 * tail
count-bound = Bound.weighted-truncated 42 17627 refl refl

private
  rearrange : ∀ a b c d → a * ((b * c) * d) ≡ (b * (a * c)) * d
  rearrange = solve-∀

  combine : ∀ count shifts sum scale denominator →
    32 * count ≤ shifts * sum →
    T (((2 * shifts * sum) * scale) <ᵇ (32 * denominator)) →
    (2 * count) * scale < denominator
  combine count shifts sum scale denominator le cert =
    N.*-cancelˡ-< 32 ((2 * count) * scale) denominator
      (N.≤-<-trans upper (N.<ᵇ⇒< ((2 * shifts * sum) * scale) (32 * denominator) cert))
    where
    upper : 32 * ((2 * count) * scale) ≤ (2 * shifts * sum) * scale
    upper = subst (_≤ (2 * shifts * sum) * scale) (sym (rearrange 32 2 count scale))
      (N.≤-trans (N.*-monoˡ-≤ scale (N.*-monoʳ-≤ 2 le))
        (N.≤-reflexive (Relation.Binary.PropositionalEquality.cong (_* scale) (sym (N.*-assoc 2 shifts sum)))))

-- Two-key exceptional-event count, with a 2^-133 scale.
scaled-count : (2 * Actual.all-shifts-count) * (2 ^ 133) < (17669 C 67)
scaled-count = combine Actual.all-shifts-count 17668 tail (2 ^ 133) (17669 C 67) count-bound certificate
