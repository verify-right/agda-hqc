{-# OPTIONS --safe --without-K #-}
-- Products with a weight-two multiplier in GF(2)[X]/(Xⁿ − 1).
--
-- For x = Xᵃ + Xᵇ the product is (x·r)ᵢ = r(i − a) ⊕ r(i − b) (`pair-product`).
-- So x·r = 0 exactly when r is invariant under rotation by d = a − b
-- (`kernel-periodic`, `periodic-kernel`). If d generates ℤ/nℤ, an invariant
-- word is constant, hence of weight 0 or n. Therefore x·r ≠ 0 whenever
-- 0 < |r| < n (`product-nonzero`). For prime n every d ≠ 0 generates
-- (`HQC.WeightTwoPrime`).
--
-- This is the elementary fact that the kernel of multiplication by
-- 1 + Xᵈ consists of the d-periodic words. See MacWilliams and Sloane,
-- The Theory of Error-Correcting Codes, 1977, Ch. 7 (cyclic codes and
-- their ideals).
open import Data.Nat.Base using (ℕ; suc)
module HQC.WeightTwoProducts (predN : ℕ) where

open import Coding.Binary using (Word; R; _xor_; _∧_; _⊞_; delta; xor-zero)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Bool.Properties using (xor-same; xor-identityʳ)
open import Data.Fin.Base as F using (Fin; toℕ)
open import Data.Nat.Base as N using (_*_; _+_; _<_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing; AbelianGroup)
import Coding.CommutingShifts R as Shifts
import Fourier.CyclicGroup predN as Cyclic
open import Algebra.FiniteSums R using (sum; sum-add; select)
open import Probability.FixedWeight using (weight)

open CommutativeRing R using (distribʳ)
module Shift = Shifts.GroupAction Cyclic.cyclic
open Cyclic using (_⊕_; neg; wrap)

n = suc predN

private
  group : AbelianGroup _ _
  group = record { Carrier = Fin n ; _≈_ = _≡_ ; _∙_ = _⊕_ ; ε = F.zero ; _⁻¹ = neg
    ; isAbelianGroup = Enumeration.Group.laws Cyclic.cyclic }
    where import Fourier.Enumeration as Enumeration
  open AbelianGroup group using (assoc; comm; identityˡ; identityʳ; inverseˡ; inverseʳ)

-- The cyclic product x·r.
_·_ : Word n → Word n → Word n
_·_ = Shift.F.act

-- Xᵃ + Xᵇ, the word with support {a, b} when a ≠ b.
pair : Fin n → Fin n → Word n
pair a b = delta a ⊞ delta b

-- The rotation amount d = a − b.
difference : Fin n → Fin n → Fin n
difference a b = neg b ⊕ a

------------------------------------------------------------------------
-- (x·r)ᵢ = r(i − a) ⊕ r(i − b).

pair-product : ∀ a b r i → (pair a b · r) i ≡ r (Shift.shift a i) xor r (Shift.shift b i)
pair-product a b r i = trans
  (Sum.sum-cong n _ _ (λ t → distribʳ (r (Shift.shift t i)) (delta a t) (delta b t)))
  (trans (sum-add n (λ t → delta a t ∧ r (Shift.shift t i)) (λ t → delta b t ∧ r (Shift.shift t i))) (cong₂ _xor_ (select n a (λ t → r (Shift.shift t i)))
                                      (select n b (λ t → r (Shift.shift t i)))))
  where import Algebra.FiniteSums R as Sum

private
  -- Rotation by b differs from rotation by a by d: −b + i = (−a + i) + (−b + a).
  shift-difference : ∀ a b i → Shift.shift b i ≡ Shift.shift a i ⊕ difference a b
  shift-difference a b i = begin
    neg b ⊕ i                        ≡⟨ cong (neg b ⊕_) (sym (identityˡ i)) ⟩
    neg b ⊕ (F.zero ⊕ i)             ≡⟨ cong (λ z → neg b ⊕ (z ⊕ i)) (sym (inverseʳ a)) ⟩
    neg b ⊕ ((a ⊕ neg a) ⊕ i)        ≡⟨ cong (neg b ⊕_) (assoc a (neg a) i) ⟩
    neg b ⊕ (a ⊕ (neg a ⊕ i))        ≡⟨ sym (assoc (neg b) a (neg a ⊕ i)) ⟩
    (neg b ⊕ a) ⊕ (neg a ⊕ i)        ≡⟨ comm (neg b ⊕ a) (neg a ⊕ i) ⟩
    (neg a ⊕ i) ⊕ (neg b ⊕ a)        ∎
    where open E.≡-Reasoning

  -- −a + (a + k) = k.
  cancel : ∀ a k → Shift.shift a (a ⊕ k) ≡ k
  cancel a k = trans (sym (assoc (neg a) a k)) (trans (cong (_⊕ k) (inverseˡ a)) (identityˡ k))

-- A word is d-periodic when it is invariant under rotation by d.
Periodic : Fin n → Word n → Set
Periodic d r = ∀ k → r k ≡ r (k ⊕ d)

-- x·r = 0 ⇒ r is (a − b)-periodic.
kernel-periodic : ∀ a b r → (∀ i → (pair a b · r) i ≡ false) → Periodic (difference a b) r
kernel-periodic a b r zero k = E.subst₂ (λ u v → r u ≡ r v) (cancel a k)
  (shift-difference a b (a ⊕ k) ⊙ cong (_⊕ difference a b) (cancel a k))
  (xor-zero _ _ (trans (sym (pair-product a b r (a ⊕ k))) (zero (a ⊕ k))))
  where _⊙_ = trans

-- r is (a − b)-periodic ⇒ x·r = 0.
periodic-kernel : ∀ a b r → Periodic (difference a b) r → ∀ i → (pair a b · r) i ≡ false
periodic-kernel a b r per i = trans (pair-product a b r i)
  (trans (cong (r (Shift.shift a i) xor_) (trans (cong r (shift-difference a b i)) (sym (per _))))
         (xor-same (r (Shift.shift a i))))

------------------------------------------------------------------------
-- Periodic words are constant when the period generates ℤ/nℤ.

-- d-periodic ⇒ (m·d)-periodic.
periodic-multiple : ∀ {d r} → Periodic d r → ∀ m k → r k ≡ r (k ⊕ wrap (m * toℕ d))
periodic-multiple {d} {r} per N.zero k = sym (cong r (identityʳ k))
periodic-multiple {d} {r} per (suc m) k = trans (periodic-multiple per m k) (trans (per _)
  (cong r (trans (assoc k w d) (cong (k ⊕_) (trans (comm w d)
    (trans (cong (_⊕ w) (sym (Cyclic.eta d))) (Cyclic.wrap-add (toℕ d) (m * toℕ d))))))))
  where w = wrap (m * toℕ d)

-- Every residue is a multiple of d.
Generates : Fin n → Set
Generates d = ∀ j → Σ ℕ (λ m → wrap (m * toℕ d) ≡ j)

constant : ∀ {d r} → Generates d → Periodic d r → ∀ j → r j ≡ r F.zero
constant {d} {r} gen per j with gen j
... | m , eq = sym (trans (periodic-multiple per m F.zero) (cong r (trans (identityˡ _) eq)))

------------------------------------------------------------------------
-- Weights of constant words.

weight-constant : ∀ {m} (r : Word m) c → (∀ j → r j ≡ c) → weight r ≡ (if c then m else 0)
weight-constant {N.zero} r false eq = refl
weight-constant {N.zero} r true eq = refl
weight-constant {suc m} r c eq with r F.zero | eq F.zero
... | .c | refl with c
...   | false = weight-constant (λ j → r (F.suc j)) false (λ j → eq (F.suc j))
...   | true = cong suc (weight-constant (λ j → r (F.suc j)) true (λ j → eq (F.suc j)))

-- A word of weight zero is the zero word.
weight-zero : ∀ {m} (r : Word m) → weight r ≡ 0 → ∀ j → r j ≡ false
weight-zero {suc m} r w0 j with r F.zero in eq
weight-zero {suc m} r w0 F.zero    | false = eq
weight-zero {suc m} r w0 (F.suc j) | false = weight-zero (λ j → r (F.suc j)) w0 j

------------------------------------------------------------------------
-- Main result.

-- If a − b generates ℤ/nℤ and 0 < |r| < n, then (Xᵃ + Xᵇ)·r ≠ 0.
product-nonzero : ∀ a b r → Generates (difference a b) → 0 < weight r → weight r < n →
  ¬ (∀ i → (pair a b · r) i ≡ false)
product-nonzero a b r gen pos small zero = excluded (r F.zero)
  (weight-constant r (r F.zero) (constant gen (kernel-periodic a b r zero)))
  where
  excluded : ∀ c → weight r ≡ (if c then n else 0) → _
  excluded false w = NP.<-irrefl (sym w) pos
  excluded true w = NP.<-irrefl w small

-- Equivalently, the product has positive weight.
product-weight : ∀ a b r → Generates (difference a b) → 0 < weight r → weight r < n →
  0 < weight (pair a b · r)
product-weight a b r gen pos small with weight (pair a b · r) in eq
... | N.zero = ⊥-elim (product-nonzero a b r gen pos small (weight-zero _ eq))
... | suc w = s≤s z≤n
