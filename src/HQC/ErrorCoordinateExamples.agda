{-# OPTIONS --safe --without-K #-}
-- Coordinates of x·r for n = 7, checked against all 2⁷ vectors r.
module HQC.ErrorCoordinateExamples where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Nat.Base using (_≡ᵇ_; _<ᵇ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.FixedWeight using (count; vectors; weight)
import HQC.ErrorCoordinates 6 as C

-- x = 1 + X + X² (weight 3), r of weight 2.
x : Fin 7 → Bool
x i = toℕ i <ᵇ 3

-- Σ_{j odd} C(3, j)·C(4, 2 − j) = C(3,1)·C(4,1) = 12 of the C(7,2) = 21
-- vectors r give (x·r)ᵢ = 1, for every coordinate i.
coordinate₀ : count (λ r → (weight r ≡ᵇ 2) ∧ C.Shift.F.act x r zero) (vectors 7) ≡ 12
coordinate₀ = refl

coordinate₄ : count (λ r → (weight r ≡ᵇ 2) ∧ C.Shift.F.act x r (suc (suc (suc (suc zero))))) (vectors 7) ≡ 12
coordinate₄ = refl


-- The parity of coordinates 0 and 1 of x·r. Here u = (circulant x)ᵀ(δ₀ ⊕ δ₁)
-- has weight 2|x| − 2·A(1) = 6 − 2·2 = 2, where A(1) = |{0,1,2} ∩ {1,2,3}| = 2.
-- So Σ_{j odd} C(2, j)·C(5, 1) = 2·5 = 10 of the 21 vectors give odd parity.
open import Coding.Binary using (dot; delta; _⊞_)

two-coordinates : count (λ r → (weight r ≡ᵇ 2) ∧ dot (delta zero ⊞ delta (suc zero)) (C.Shift.F.act x r)) (vectors 7) ≡ 10
two-coordinates = refl
