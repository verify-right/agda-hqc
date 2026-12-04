{-# OPTIONS --safe --without-K #-}
-- The parity of a cyclic product: |x·r| ≡ |x|·|r| (mod 2).
--
-- Evaluation at X = 1 is a ring homomorphism F₂[X]/(Xⁿ − 1) → F₂, and the
-- value of a word at 1 is the parity of its weight. In sums:
--   Σᵢ (x·r)ᵢ = Σᵢ Σₜ xₜ r(i − t) = Σₜ xₜ Σᵢ r(i − t) = (Σₜ xₜ)(Σᵢ rᵢ),
-- using that i ↦ i − t permutes the coordinates (`translate`).
--
-- Consequently the weight of the HQC error x·r₂ + y·r₁ + e has the fixed
-- parity of ω·ω_r + ω·ω_r + ω_e = ω_e (before truncation), for every
-- choice of the sparse vectors.
open import Data.Nat.Base using (ℕ; suc)
module HQC.Augmentation (predN : ℕ) where

open import Coding.Binary using (Word; R; _xor_; _∧_)
open import Data.Bool.Base using (Bool)
open import Data.Fin.Base as F using (Fin)
import Data.Fin.Permutation as P
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (AbelianGroup)
import Algebra.Properties.AbelianGroup as AG
open import Algebra.FiniteSums R using (sum; sum-cong; sum-swap; sum-mulˡ; sum-mulʳ)
import Algebra.Properties.CommutativeMonoid.Sum as S
open import Algebra.Bundles using (CommutativeRing)
import Fourier.CyclicGroup predN as Cyclic
open import Probability.FixedWeight using (weight; odd)
open import HQC.ErrorCoordinates predN using (xor-sum; reflect)
open import HQC.WeightTwoProducts predN using (_·_; module Shift)
open Cyclic using (_⊕_; neg)

n = suc predN

private
  group : AbelianGroup _ _
  group = record { Carrier = Fin n ; _≈_ = _≡_ ; _∙_ = _⊕_ ; ε = F.zero ; _⁻¹ = neg
    ; isAbelianGroup = Enumeration.Group.laws Cyclic.cyclic }
    where import Fourier.Enumeration as Enumeration
  open AbelianGroup group using (assoc; comm; identityʳ; inverseˡ; inverseʳ)
  open AG group using (⁻¹-involutive; ⁻¹-∙-comm)

  module Σ = S (CommutativeRing.+-commutativeMonoid R)

  -- Σ over a permuted index is the same sum.
  permute : ∀ (π : P.Permutation n n) (f : Fin n → Bool) → sum n f ≡ sum n (λ i → f (π P.⟨$⟩ʳ i))
  permute π f = Σ.sum-permute f π

  -- −t + (−i + t) = −i.
  step₁ : ∀ t i → neg t ⊕ (neg i ⊕ t) ≡ neg i
  step₁ t i = trans (cong (neg t ⊕_) (comm (neg i) t))
    (trans (sym (assoc (neg t) t (neg i))) (trans (cong (_⊕ neg i) (inverseˡ t)) (trans (comm F.zero (neg i)) (identityʳ (neg i)))))

  -- −(−i + 0) = i.
  step₂ : ∀ i → neg (neg i ⊕ F.zero) ≡ i
  step₂ i = trans (cong neg (identityʳ (neg i))) (⁻¹-involutive i)

-- Σᵢ f(i − t) = Σᵢ f(i).
translate : ∀ t (f : Fin n → Bool) → sum n (λ i → f (Shift.shift t i)) ≡ sum n f
translate t f = trans (permute (reflect t) (λ i → f (Shift.shift t i)))
  (trans (sum-cong n _ _ (λ i → cong f (step₁ t i)))
  (trans (permute (reflect F.zero) (λ i → f (neg i)))
  (sum-cong n _ _ (λ i → cong f (step₂ i)))))

-- Σᵢ (x·r)ᵢ = (Σ x)(Σ r).
augmentation : ∀ (x r : Word n) → sum n (x · r) ≡ sum n x ∧ sum n r
augmentation x r = trans (sum-swap n n (λ i t → x t ∧ r (Shift.shift t i)))
  (trans (sum-cong n _ _ (λ t → trans (sum-mulˡ n (x t) (λ i → r (Shift.shift t i))) (cong (x t ∧_) (translate t r))))
  (sum-mulʳ n (sum n r) x))

-- |x·r| ≡ |x|·|r| (mod 2).
weight-parity : ∀ (x r : Word n) → odd (weight (x · r)) ≡ odd (weight x) ∧ odd (weight r)
weight-parity x r = trans (sym (xor-sum (x · r))) (trans (augmentation x r) (cong₂ _∧_ (xor-sum x) (xor-sum r)))
