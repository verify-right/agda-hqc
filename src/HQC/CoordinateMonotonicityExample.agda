{-# OPTIONS --safe --without-K #-}
module HQC.CoordinateMonotonicityExample where

open import Data.Nat.Base using (z≤n; s≤s)
open import Data.Fin.Base using (zero)
import Data.Rational.Base as Q
import HQC.CoordinateMonotonicity 2 as C

-- All five weights are one; 2·1·1 < 3 and 2·1 < 3.
module E = C.Result 1 1 1 1 0
  (s≤s z≤n) (s≤s z≤n) (s≤s z≤n) (s≤s z≤n) (s≤s z≤n)
  (s≤s z≤n) (s≤s z≤n) (s≤s z≤n) (s≤s z≤n)
  (s≤s (s≤s (s≤s z≤n))) (s≤s (s≤s (s≤s z≤n))) (s≤s (s≤s (s≤s z≤n)))

three-to-four : E.Q.probability zero Q.< E.P.probability zero
three-to-four = E.decreasing zero zero
