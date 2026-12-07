{-# OPTIONS --safe --without-K #-}
-- Distinct nonzero nodes and one nonzero magnitude cannot have all initial
-- positive power moments zero.
module HQC.BMSyndromeNonzero where

open import HQC.Byte
open import HQC.Field using (Distinct)
open import HQC.Moments using (positive-sparse-zero)
open import HQC.BMRecurrence using (weight≤length)
open import HQC.Evaluator using (checks)
import Data.Empty
open import Data.Nat.Base using (ℕ; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; lookup)
import Data.Vec.Properties as VP
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong; trans)

nonzero-syndrome : ∀ {s} (xs es : Vec Byte s) → Distinct xs →
  (∀ i → lookup xs i ≢ 0𝔽) → (i : Fin s) → lookup es i ≢ 0𝔽 →
  (∀ j → j < s → checks xs es j ≡ 0𝔽) → Data.Empty.⊥
nonzero-syndrome xs es distinct nonzero i active vanish = active
  (trans (cong (λ v → lookup v i)
    (positive-sparse-zero xs es distinct nonzero _ (weight≤length es) vanish))
    (VP.lookup-replicate i 0𝔽))
