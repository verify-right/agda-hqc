{-# OPTIONS --safe --without-K #-}
-- Key-aware Gilbert construction under the natural weight bounds.
open import Data.Nat.Base using (ℕ; suc; _≤_)
module HQC.KnownKeyGilbertBound (predN w wr : ℕ) (w≤n : w ≤ suc predN) (wr≤n : wr ≤ suc predN) where

open import Data.Bool.Base using (true; false; T)
open import Data.Nat.Base using (_≡ᵇ_)
import Data.Nat.Properties as N
open import Data.Vec.Base using (lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.FixedWeight using (weight)
open import Probability.WordEnumeration using (fixed-vector; fixed-vector-weight)
import HQC.KnownKeyGilbert as K

private
  true-of-T : ∀ {b} → T b → b ≡ true
  true-of-T {true} _ = refl
  true-of-T {false} ()
  secret = fixed-vector (suc predN) w w≤n
  error = fixed-vector (suc predN) wr wr≤n
  secret-ok : (weight (lookup secret) ≡ᵇ w) ≡ true
  secret-ok = true-of-T (N.≡⇒≡ᵇ _ _ (fixed-vector-weight (suc predN) w w≤n))
  error-ok : (weight (lookup error) ≡ᵇ wr) ≡ true
  error-ok = true-of-T (N.≡⇒≡ᵇ _ _ (fixed-vector-weight (suc predN) wr wr≤n))

module Construction = K predN w wr secret error secret-ok error-ok
open Construction using (constructed; code-size; size-bound; Error; unique-correction) public
