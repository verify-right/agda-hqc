{-# OPTIONS --safe --without-K #-}
-- The sum of cyclic autocorrelations counts all ordered pairs of ones.
open import Data.Nat.Base using (ℕ; suc; _*_)
module HQC.AutocorrelationMass (predN : ℕ) where

open import Data.Bool.Base using (_∧_; if_then_else_)
import Data.Nat.Properties as N
import Algebra.Properties.Semiring.Sum N.+-*-semiring as Σ
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans)
open import Probability.FixedWeight using (Vector; weight)
open import Probability.WordMoments using (weight-sum; weight-square)
import Fourier.CyclicGroup predN as C
open import Fourier.Enumeration using (Group)
open import HQC.Runs predN using (n; autocorrelation)

-- Every ordered pair of ones appears for exactly one cyclic shift.
total : ∀ (x : Vector n) → Σ.sum (λ d → autocorrelation d x) ≡ weight x * weight x
total x = trans (Σ.sum-cong-≗ (λ d → weight-sum (λ t → x t ∧ x (t C.⊕ d))))
  (trans (Σ.∑-comm (λ d t → if x t ∧ x (t C.⊕ d) then 1 else 0))
  (trans (Σ.sum-cong-≗ (λ t → sym (Σ.∑-permute (λ j → if x t ∧ x j then 1 else 0) (Group.translate C.cyclic t))))
    (sym (weight-square x))))
