{-# OPTIONS --safe --without-K #-}
module HQC.SameKeyShellExample where

open import Data.Nat.Base using (_≤_; _*_; _^_)
open import Probability.Finite using (Finite)
open import Probability.FixedWeight using (count; choose; upto)
import HQC.SameKeyDifferenceCount 0 0 0 as D
import HQC.SameKeyShellCount 0 0 0 as S

-- At length one with zero-weight components, both sides equal one.
example : count D.image (Finite.elements D.W) ≤ choose 1 0 ^ 2 * (upto (λ j → choose 1 (2 * j)) 0) ^ 3
example = S.theorem-1-count
