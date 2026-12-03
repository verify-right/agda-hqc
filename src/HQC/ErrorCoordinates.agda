{-# OPTIONS --safe --without-K #-}
-- Coordinates of a cyclic product x·r over GF(2) are intersection
-- parities. With σᵢ(j) = i − j,
--
--   (x·r)ᵢ = ⊕ⱼ xⱼ ∧ r(i − j) = parity |(x ∘ σᵢ) ∧ r|,   |x ∘ σᵢ| = |x|.
--
-- Hence, for any fixed x, the number of weight-b vectors r with
-- (x·r)ᵢ = 1 is Σ_{j ≤ b, j odd} C(|x|, j)·C(n − |x|, b − j), the same
-- for every coordinate i (`coordinate-count`). For r uniform among
-- weight-b vectors this is the exact distribution of one coordinate of
-- x·r. It says nothing about the joint distribution of several
-- coordinates, which are not independent.
open import Data.Nat.Base using (ℕ; suc)
module HQC.ErrorCoordinates (predN : ℕ) where

open import Coding.Binary using (Word; R; _xor_; _∧_)
open import Data.Bool.Base using (Bool; true; false; not; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc)
import Data.Fin.Permutation as P
open import Data.Nat.Base using (_≡ᵇ_; _*_; _∸_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (AbelianGroup)
import Algebra.Properties.AbelianGroup as AG
import Coding.CommutingShifts R as Shifts
import Fourier.CyclicGroup predN as Cyclic
open import Algebra.FiniteSums R using (sum)
open import Probability.FixedWeight as FW using (weight; zeros; common; odd; count; vectors; upto; choose)

module Shift = Shifts.GroupAction Cyclic.cyclic
n = suc predN

------------------------------------------------------------------------
-- XOR sums are parities of weights.

xor-sum : ∀ {m} (b : Fin m → Bool) → sum m b ≡ odd (weight b)
xor-sum {ℕ.zero} b = refl
  where import Data.Nat.Base as ℕ
xor-sum {suc m} b with b zero
... | true = cong not (xor-sum (λ i → b (suc i)))
... | false = xor-sum (λ i → b (suc i))

------------------------------------------------------------------------
-- The reflection j ↦ i − j.

private
  group : AbelianGroup _ _
  group = record { Carrier = Fin n ; _≈_ = _≡_ ; _∙_ = Cyclic._⊕_ ; ε = Fin.zero ; _⁻¹ = Cyclic.neg
    ; isAbelianGroup = Enumeration.Group.laws Cyclic.cyclic }
    where import Fourier.Enumeration as Enumeration

  open AbelianGroup group using (assoc; inverseˡ; identityʳ)
  open AG group using (⁻¹-involutive; ⁻¹-∙-comm)

  -- σᵢ(σᵢ(j)) = j.
  involution : ∀ i j → Shift.shift (Shift.shift j i) i ≡ j
  involution i j = begin
    Cyclic.neg (Cyclic.neg j Cyclic.⊕ i) Cyclic.⊕ i
      ≡⟨ cong (Cyclic._⊕ i) (sym (⁻¹-∙-comm (Cyclic.neg j) i)) ⟩
    (Cyclic.neg (Cyclic.neg j) Cyclic.⊕ Cyclic.neg i) Cyclic.⊕ i
      ≡⟨ assoc (Cyclic.neg (Cyclic.neg j)) (Cyclic.neg i) i ⟩
    Cyclic.neg (Cyclic.neg j) Cyclic.⊕ (Cyclic.neg i Cyclic.⊕ i)
      ≡⟨ cong₂ Cyclic._⊕_ (⁻¹-involutive j) (inverseˡ i) ⟩
    j Cyclic.⊕ Fin.zero
      ≡⟨ identityʳ j ⟩
    j ∎
    where open E.≡-Reasoning

reflect : Fin n → P.Permutation n n
reflect i = P.permutation (λ j → Shift.shift j i) (λ j → Shift.shift j i) (involution i) (involution i)

------------------------------------------------------------------------
-- Coordinates of x·r.

-- (x·r)ᵢ = parity |(x ∘ σᵢ) ∧ r|.
coordinate : ∀ (x r : Word n) i → Shift.F.act x r i ≡ odd (common (λ j → x (Shift.shift j i)) r)
coordinate x r i = trans (xor-sum (λ j → x j ∧ r (Shift.shift j i))) (cong odd (FW.common-permute (reflect i) x r))

-- The number of weight-b vectors r with (x·r)ᵢ = 1.
coordinate-count : ∀ (x : Word n) i b →
  count (λ r → (weight r ≡ᵇ b) ∧ Shift.F.act x r i) (vectors n)
    ≡ upto (λ j → if odd j then choose (weight x) j * choose (zeros x) (b ∸ j) else 0) b
coordinate-count x i b =
  trans (FW.count-cong (λ r → cong ((weight r ≡ᵇ b) ∧_) (coordinate x r i)) (vectors n))
    (trans (FW.odd-overlap x′ b)
      (cong₂ (λ a m → upto (λ j → if odd j then choose a j * choose m (b ∸ j) else 0) b)
        (FW.weight-permute (reflect i) x) (FW.zeros-permute (reflect i) x)))
  where
  x′ = λ j → x (Shift.shift j i)
