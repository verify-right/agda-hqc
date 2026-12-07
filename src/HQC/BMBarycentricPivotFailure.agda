{-# OPTIONS --safe --without-K #-}
-- Combine pivot uniqueness with the deterministic decoder consequence.
module HQC.BMBarycentricPivotFailure where

open import HQC.Byte
open import HQC.Field using (Distinct)
import HQC.BMBarycentricPivot as Pivot
import HQC.BMBarycentricFailure as Failure
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; _∷_; lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module First {t : ℕ} (β : Byte) (xs es : Vec Byte t)
  (distinct : Distinct (β ∷ xs)) (βnz : β ≢ 0𝔽)
  (nonzero : ∀ i → lookup (β ∷ xs) i ≢ 0𝔽)
  (active : ∀ i → lookup es i ≢ 0𝔽) where

  module P = Pivot.First β xs es distinct βnz nonzero active
  open P public using (unique)

  module For (e : Byte) (enz : e ≢ 0𝔽) where
    module PE = P.For e enz
    module F = Failure.Case (β ∷ xs) (e ∷ es) distinct nonzero PE.all-active
    open F public using (nonzero-window)

    -- If the pivot is not exceptional, a wrong systematic coordinate
    -- cannot be repaired by the executable finite decoder.
    module Good (nz : PE.C.D ≢ 0𝔽) where
      module R = F.Sufficient nz
      open R public using (unchanged; repair-unchanged; repair-fails)
