{-# OPTIONS --safe --without-K #-}
module HQC.DifferenceCountExample where

open import Data.Nat.Base using (_≤_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Finite using (Finite)
open import Probability.FixedWeight using (count; choose)
import HQC.DifferenceCount 0 0 0 as D

-- At length one with zero-weight components, the only difference is zero.
count-zero : count D.image (Finite.elements D.W) ≡ 1
count-zero = refl

bound-zero : count D.image (Finite.elements D.W) ≤ choose 1 0 Data.Nat.Base.^ 4 Data.Nat.Base.* choose 1 0 Data.Nat.Base.^ 6
bound-zero = D.lemma-4-count
