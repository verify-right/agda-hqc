{-# OPTIONS --safe --without-K #-}
open import Data.Nat.Base using (ℕ; suc)
-- Reindexing a two-point column word. With σ_a(j) = a − j (the shift of
-- `ErrorCoordinates`), the word j ↦ x(a − j) ⊕ x(b − j) has the weight of
-- x ⊕ rot_d x with d = b − a (`pair-weight`), because j ↦ a − j is a
-- permutation (`ErrorCoordinates.reflect`) and (a − j) + (b − a) = b − j.
-- With `Coding.Binary.two-point` and `RunCount.xor-ends`, the column word
-- of the mask δ_a ⊞ δ_b under multiplication by x has weight 2·ends_d(x).
-- Words have length m + 2, as in `HQC.RunCount m`.
module HQC.PairReindex (m : ℕ) where

open import Data.Bool.Base using (_xor_)
open import Data.Nat.Base using (_*_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Probability.FixedWeight using (Vector; weight; weight-cong; weight-permute)
import Fourier.CyclicGroup (suc m) as Cyclic
open Cyclic using (_⊕_; neg)
open import HQC.ErrorCoordinates (suc m) using (module Shift; reflect)
open import HQC.RunCount m using (xor-ends)
open import HQC.Runs (suc m) using (ends)

private
  -- (s ⊕ a) ⊕ (−a ⊕ b) = s ⊕ b.
  cancel : ∀ s a b → (s ⊕ a) ⊕ (neg a ⊕ b) ≡ s ⊕ b
  cancel s a b = trans (Cyclic.assoc s a (neg a ⊕ b))
    (cong (s ⊕_) (trans (sym (Cyclic.assoc a (neg a) b))
      (trans (cong (_⊕ b) (trans (Cyclic.comm a (neg a)) (Cyclic.inv a))) (Cyclic.eta b))))

pair-weight : ∀ (x : Vector (suc (suc m))) a b →
  weight (λ j → x (Shift.shift j a) xor x (Shift.shift j b)) ≡ weight (λ t → x t xor x (t ⊕ (neg a ⊕ b)))
pair-weight x a b = trans
  (weight-cong {suc (suc m)} (λ j → cong (λ i → x (Shift.shift j a) xor x i) (sym (cancel (neg j) a b))))
  (weight-permute (reflect a) (λ t → x t xor x (t ⊕ (neg a ⊕ b))))

pair-ends : ∀ (x : Vector (suc (suc m))) a b →
  weight (λ j → x (Shift.shift j a) xor x (Shift.shift j b)) ≡ 2 * ends (neg a ⊕ b) x
pair-ends x a b = trans (pair-weight x a b) (xor-ends (neg a ⊕ b) x)
