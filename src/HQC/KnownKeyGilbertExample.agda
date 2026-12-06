{-# OPTIONS --safe --without-K #-}
module HQC.KnownKeyGilbertExample where

open import Data.Bool.Base using (false)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (refl)
import HQC.KnownKeyGilbert 0 0 0 (false ∷ []) (false ∷ []) refl refl as K

-- The construction and the same-key correction guarantee specialize at
-- length one with zero-weight components.
size = K.size-bound
correct = K.unique-correction

open import Data.Nat.Base using (z≤n)
import HQC.KnownKeyGilbertBound 0 0 0 z≤n z≤n as Natural

-- Canonical witnesses are constructed from the weight bounds.
natural-size = Natural.size-bound
