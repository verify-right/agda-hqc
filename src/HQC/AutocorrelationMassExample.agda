{-# OPTIONS --safe --without-K #-}
module HQC.AutocorrelationMassExample where

open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
import Data.Nat.Properties as N
import Algebra.Properties.Semiring.Sum N.+-*-semiring as Σ
open import HQC.PairUnitExample using (marked)
open import HQC.Runs 5 using (autocorrelation)
open import HQC.AutocorrelationMass 5 using (total)

-- The two marked positions give four ordered pairs across all shifts.
example : Σ.sum (λ d → autocorrelation d marked) ≡ 4
example = total marked
