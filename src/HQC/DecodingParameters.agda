{-# OPTIONS --safe --without-K #-}
module HQC.DecodingParameters where

open import HQC.Parameters
import HQC.OuterGuarantees as O
import HQC.MinimumDistance as Min
open import HQC.Field using (Distinct; distinct?)
open import HQC.Byte using (0𝔽; _≟_)
open import Data.Fin.Base using (_↑ˡ_)
import Data.Fin.Properties as FP
open import Data.Vec.Base using (lookup)
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Relation.Nullary.Decidable using (from-yes; ¬?)

module Level1 where
  open HQC1 using (generator; roots)
  open O.Code 14 16 3
  distinct : Distinct xs
  distinct = from-yes (distinct? xs)
  nonzero : ∀ i → lookup xs i ≢ 0𝔽
  nonzero = from-yes (FP.all? (λ i → ¬? (lookup xs i ≟ 0𝔽)))
  open WithCode generator roots distinct nonzero public
  module Minimum = Min.Code.At 15 15 distinct nonzero generator roots
  module PKE = Ring 17668 (_↑ˡ 5)

module Level3 where
  open HQC3 using (generator; roots)
  open O.Code 15 24 5
  distinct : Distinct xs
  distinct = from-yes (distinct? xs)
  nonzero : ∀ i → lookup xs i ≢ 0𝔽
  nonzero = from-yes (FP.all? (λ i → ¬? (lookup xs i ≟ 0𝔽)))
  open WithCode generator roots distinct nonzero public
  module Minimum = Min.Code.At 16 23 distinct nonzero generator roots
  module PKE = Ring 35850 (_↑ˡ 11)

module Level5 where
  open HQC5 using (generator; roots)
  open O.Code 28 32 5
  distinct : Distinct xs
  distinct = from-yes (distinct? xs)
  nonzero : ∀ i → lookup xs i ≢ 0𝔽
  nonzero = from-yes (FP.all? (λ i → ¬? (lookup xs i ≟ 0𝔽)))
  open WithCode generator roots distinct nonzero public
  module Minimum = Min.Code.At 29 31 distinct nonzero generator roots
  module PKE = Ring 57636 (_↑ˡ 37)

