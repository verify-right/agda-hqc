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
