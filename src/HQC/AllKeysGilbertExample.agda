{-# OPTIONS --safe --without-K #-}
module HQC.AllKeysGilbertExample where

open import Data.Nat.Base using (z≤n)
import HQC.AllKeysGilbert 0 0 0 z≤n z≤n as A

-- At length one, zero-weight secret and error words satisfy the hypotheses.
size = A.size-bound
correct = A.unique-correction
