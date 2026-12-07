{-# OPTIONS --safe --without-K #-}
module HQC.BMFiniteExample where

open import HQC.Byte
import HQC.ReedSolomon as RS
private module R = RS.L
open import HQC.BMRegisters using (Beyond; pair)
open import HQC.BMFiniteConvolution using (pair-zero-on)
import HQC.BMInvariant as BM
import HQC.SyndromeDecoder as S
open import HQC.TruncatedSeries using (unit; sample)
open import Data.Nat.Base using (zero; suc; _≤_; _<_; s≤s)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

y : Data.Nat.Base.ℕ → Byte
y _ = 0𝔽

degree : Beyond 2 unit
degree (suc (suc j)) (s≤s (s≤s _)) = refl

rows-zero : ∀ j → 1 ≤ j → j < 4 → pair unit y j ≡ 0𝔽
rows-zero j _ _ = pair-zero-on unit y j (λ i _ → R.zeroʳ (unit i))

module Example = BM.Finite 1 4 y unit degree refl rows-zero

locator-zero : S.locator 1 (sample y 0 4) ≡ 1𝔽 ∷ 0𝔽 ∷ []
locator-zero = refl

checked-recurrence : ∀ j → 1 ≤ j → j < 4 →
  HQC.TruncatedSeries.conv (S.locator 1 (sample y 0 4)) y j ≡ 0𝔽
checked-recurrence = Example.locator-recurrence
