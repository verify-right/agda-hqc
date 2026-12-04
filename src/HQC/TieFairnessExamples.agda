{-# OPTIONS --safe --without-K #-}
-- RM(1,1) with two copies: symbol (h, c) ↦ (c, c, h ⊕ c, h ⊕ c). The
-- error 1000 is at distance 1 from 0000 and 1100 (symbol (1, 1)) and at
-- distance 3 from the others: a two-way tie. Exactly 2 of the 4 sent
-- symbols are decoded correctly (`TieFairness.two-way-tie`).
module HQC.TieFairnessExamples where

open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import HQC.ReedMuller using (Block; fork; leaf; encode; decode)
open import HQC.MaximumLikelihood using (_≟_)
open import HQC.TieFairness using (tally; _⊞_)

e : Block 1 2
e = fork (leaf (true ∷ false ∷ [])) (leaf (false ∷ false ∷ []))

half-correct : tally (λ x → does (decode (e ⊞ encode 2 x) ≟ x)) ≡ 2
half-correct = refl
