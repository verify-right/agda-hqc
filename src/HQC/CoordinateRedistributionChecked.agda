{-# OPTIONS --safe --without-K #-}
-- Turn a checked redistribution certificate into a probability inequality.
module HQC.CoordinateRedistributionChecked where

open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _∸_)
open import Data.Bool.Base using (T)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Fin.Base using (Fin)
import Data.Rational.Base as Q
open import Probability.Redistribution using (conditions; conditions-sound)
import HQC.CoordinateRedistribution as C

module Result (a m wr δ : ℕ) (valid : T (conditions (suc a) m (suc wr) δ)) where
  guards = conditions-sound (suc a) m (suc wr) δ valid
  module Base = C a m (suc wr ∸ δ ∸ 2) (wr + 2 * δ)
  module Step = Base.Result
    (proj₁ guards) (proj₁ (proj₂ guards)) (proj₂ (proj₂ guards))

  -- The certificate checks every arithmetic hypothesis used in the step.
  decreasing : ∀ (i j : Fin (suc (a + m))) → Step.After.probability j Q.< Step.Before.probability i
  decreasing = Step.decreasing
