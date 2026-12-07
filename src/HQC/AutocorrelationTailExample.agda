{-# OPTIONS --safe --without-K #-}
module HQC.AutocorrelationTailExample where

open import Data.Nat.Base using (_≤ᵇ_; _≡ᵇ_)
open import Data.Nat.Primality using (prime?)
open import Data.Fin.Base as F using (zero; suc)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Probability.FixedWeight using (weight; vectors; total)
open import HQC.Runs 6 using (autocorrelation)
open import HQC.AutocorrelationTail 5 (from-yes (prime? 7))

-- Seven weight-three words have autocorrelation at least two at shift one.
example : total (λ x → if weight x ≡ᵇ 3 then
  (if 2 ≤ᵇ autocorrelation (suc zero) x then 1 else 0) else 0) (vectors 7) ≡ 7
example = trans (tail-by-runs (suc zero) (λ ()) 3 2) refl
