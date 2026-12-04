{-# OPTIONS --safe --without-K #-}
-- Model 2 at n = 5, |x| = |r| = 2 (coordinates 0, 1, 2, sum s = 4): for each
-- parity weight m, the mass of parity words of weight m computed from the
-- enumeration `HQC.Model2.product-mass` equals the coefficient
-- [z^4 u^m] (E + u·O)⁵ of `HQC.Model2Weights.weight-law`.
module HQC.Model2WeightExamples where

open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using (map; upTo)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.FixedWeight using (weight; vectors; total)
import HQC.Model2 5 2 2 as M
import HQC.Model2Weights 5 2 2 as W
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Coding.BlockFailure +-*-commutativeSemiring using (shells)

by-enumeration : ℕ → ℕ
by-enumeration m = total (λ u → if weight u ≡ᵇ m then M.product-mass u else 0) (vectors 5)

agree : map by-enumeration (upTo 6) ≡ map (shells (W.coordinates 5) (W.decoders 5) 4) (upTo 6)
agree = refl
