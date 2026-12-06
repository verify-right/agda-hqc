{-# OPTIONS --safe --without-K #-}
module HQC.SameKeyDifferenceExample where

open import Data.Bool.Base using (false; true)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Finite using (Finite)
open import Probability.FixedWeight using (count)
import HQC.SameKeyDifferenceCount 0 0 0 as D
import HQC.DifferenceCount 0 0 0 as G

zero-word = false ∷ []
local-zero : D.image zero-word ≡ true
local-zero = refl

global-zero : G.image zero-word ≡ true
global-zero = D.contained zero-word local-zero

one-difference : count D.image (Finite.elements D.W) ≡ 1
one-difference = refl
