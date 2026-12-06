{-# OPTIONS --safe --without-K #-}
module HQC.CoordinateFiveSourceExample where

open import Data.Fin.Base using (zero)
open import Data.Integer.Base using (-[1+_])
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Probability.Characters using (χ)
import HQC.CoordinateFiveSource 0 as One
import HQC.RotationLaw 0 as A

-- At length one, the only error word of weight one is one.
deterministic-one : χ (λ s → A.actual-word s zero) (A.actual 0 0 0 0 1) ≡ -[1+ 0 ]
deterministic-one = trans (One.five-source-character 0 0 0 0 0 zero) refl

open import Data.Integer.Base using (+_)
open import Probability.FixedWeight using (count)
one-error-count : + 2 Data.Integer.Base.* + count (λ s → A.actual-word s zero) (A.actual 0 0 0 0 1) ≡ + 2
one-error-count = refl

open import Data.Nat.Base using (z≤n; s≤s)
open import Data.List.Base using (_∷_; lookup)
import Probability.Rational as R
open import Data.Rational.Base using (1ℚ)
module U = One.UniformSample 0 0 0 0 0 z≤n z≤n z≤n z≤n (s≤s z≤n)
normalized-one : R.Pr (R.weights U.distribution) (λ j → A.actual-word (lookup (U.first ∷ U.rest) j) zero) ≡ 1ℚ
normalized-one = refl
