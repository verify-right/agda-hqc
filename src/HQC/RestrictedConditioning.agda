{-# OPTIONS --safe --without-K #-}
-- Denominator-free comparison of projected shell and Bernoulli weights.
module HQC.RestrictedConditioning where

open import Data.Nat.Base using (ℕ; _+_; _∸_; _*_; _^_; _≤_; _≤ᵇ_; z≤n)
import Data.Nat.Properties as N
open import Data.List.Base as L using (length; lookup)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Binary.PropositionalEquality using (sym)
open import Probability.FixedWeight using (vectors; weight; choose)
import Probability.Weights N.+-*-commutativeSemiring as W
import Probability.Counting as C

module Comparison (n e s c d : ℕ) where
  outcomes = vectors s
  word = L.lookup outcomes

  -- A fixed projected word of weight f has this many completions to
  -- a full weight-e word, provided its support has s positions.
  shell : Fin (length outcomes) → ℕ
  shell i = if weight (word i) ≤ᵇ e then choose (n ∸ s) (e ∸ weight (word i)) else 0

  -- Unnormalized iid weights for p = e/n.
  bernoulli : Fin (length outcomes) → ℕ
  bernoulli i = e ^ weight (word i) * (n ∸ e) ^ (s ∸ weight (word i))

  -- The pointwise certificate applies to the actual projection only after
  -- its fixed-weight fibre count has been established separately.
  transfer :
    (∀ i → (d * n ^ s) * shell i ≤ (c * choose n e) * bernoulli i) →
    ∀ g → (d * n ^ s) * W.E shell g ≤ (c * choose n e) * W.E bernoulli g
  transfer cert g = N.≤-trans
    (N.≤-reflexive (sym (W.E-weights shell (d * n ^ s) g)))
    (C.dominated {w = λ i → (d * n ^ s) * shell i} {v = bernoulli}
      (c * choose n e) cert g (λ _ → z≤n))
