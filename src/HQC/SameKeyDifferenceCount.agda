{-# OPTIONS --safe --without-K #-}
-- Difference counts when the two noise words share their secret words.
-- Related: Theorem 1 of https://eprint.iacr.org/2025/648.
open import Data.Nat.Base using (ℕ; suc)
module HQC.SameKeyDifferenceCount (predN w wr : ℕ) where

open import Data.Bool.Base using (Bool; true)
open import Data.Nat.Base using (_≤_; _≡ᵇ_; _*_; _^_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_ )
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup)
import Data.Vec.Properties as VP
open import Relation.Binary.PropositionalEquality using (_≡_; subst)
open import Coding.Binary using (_⊞_)
open import Probability.Finite using (Finite; product)
open import Probability.FixedWeight using (weight; count; choose)
open import Probability.TupleImages using (module Enumerated)
open import Probability.WordEnumeration using (weight-count)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
import HQC.DifferenceCount predN w wr as Global

n = suc predN
WordVec = Global.WordVec
Tuple = Vec WordVec 8
W = Global.W
parameters : Vec ℕ 8
parameters = w ∷ w ∷ wr ∷ wr ∷ wr ∷ wr ∷ wr ∷ wr ∷ []
component : Fin 8 → WordVec → Bool
component i x = weight (lookup x) ≡ᵇ lookup parameters i

-- Use the same secret words for both errors.
expand : Tuple → Global.Tuple
expand (x ∷ y ∷ r₁ ∷ r₂ ∷ e ∷ r₁′ ∷ r₂′ ∷ e′ ∷ []) =
  x ∷ y ∷ r₁ ∷ r₂ ∷ e ∷ x ∷ y ∷ r₁′ ∷ r₂′ ∷ e′ ∷ []

difference : Tuple → WordVec
difference xs = Global.difference (expand xs)

-- The same-key difference depends only on three XOR differences.
factorization : ∀ x y r₁ r₂ e s₁ s₂ f →
  difference (x ∷ y ∷ r₁ ∷ r₂ ∷ e ∷ s₁ ∷ s₂ ∷ f ∷ []) ≡
  V.tabulate (Global.Core.noise (lookup x) (lookup y)
    (lookup r₁ ⊞ lookup s₁) (lookup r₂ ⊞ lookup s₂) (lookup e ⊞ lookup f))
factorization x y r₁ r₂ e s₁ s₂ f = VP.tabulate-cong
  (λ i → Global.Core.noise-add (lookup x) (lookup y) (lookup r₁) (lookup r₂) (lookup e) (lookup s₁) (lookup s₂) (lookup f) i)
module Image = Enumerated W W 8 component difference
open Image using (image; covered; complete; cardinality) public

binomial-product : count image (Finite.elements W) ≤ product W (λ i → choose n (lookup parameters i))
binomial-product = subst (count image (Finite.elements W) ≤_)
  (Image.Estimate.product-cong (λ i → weight-count n (lookup parameters i))) cardinality

private
  product-identity : ∀ a b → product W (λ i → lookup (a ∷ a ∷ b ∷ b ∷ b ∷ b ∷ b ∷ b ∷ []) i) ≡ a ^ 2 * b ^ 6
  product-identity a b = arith a b
    where
    arith : ∀ a b → a * (a * (b * (b * (b * (b * (b * (b * 1))))))) ≡
      (a * (a * 1)) * (b * (b * (b * (b * (b * (b * 1))))))
    arith = solve-∀

-- A first key-aware estimate, before using exact difference shells.
cardinality-bound : count image (Finite.elements W) ≤ choose n w ^ 2 * choose n wr ^ 6
cardinality-bound = subst (count image (Finite.elements W) ≤_) (product-identity (choose n w) (choose n wr)) binomial-product

open import Data.Bool.Base using (false; _∧_)
open import Probability.TupleImages using (valid)

private
  duplicate : ∀ a b c d e f g h →
    a ∧ (b ∧ (c ∧ (d ∧ (e ∧ (f ∧ (g ∧ (h ∧ true))))))) ≡ true →
    a ∧ (b ∧ (c ∧ (d ∧ (e ∧ (a ∧ (b ∧ (f ∧ (g ∧ (h ∧ true))))))))) ≡ true
  duplicate false b c d e f g h ()
  duplicate true false c d e f g h ()
  duplicate true true false d e f g h ()
  duplicate true true true false e f g h ()
  duplicate true true true true false f g h ()
  duplicate true true true true true f g h ok = ok

  expand-valid : ∀ xs → valid component xs ≡ true → valid Global.component (expand xs) ≡ true
  expand-valid (x ∷ y ∷ r₁ ∷ r₂ ∷ e ∷ r₁′ ∷ r₂′ ∷ e′ ∷ []) = duplicate
    (weight (lookup x) ≡ᵇ w) (weight (lookup y) ≡ᵇ w)
    (weight (lookup r₁) ≡ᵇ wr) (weight (lookup r₂) ≡ᵇ wr) (weight (lookup e) ≡ᵇ wr)
    (weight (lookup r₁′) ≡ᵇ wr) (weight (lookup r₂′) ≡ᵇ wr) (weight (lookup e′) ≡ᵇ wr)

-- The union of same-key difference sets is a subset of the unrestricted set.
contained : ∀ y → image y ≡ true → Global.image y ≡ true
contained y yes with covered y yes
... | xs , ok , eq =
  subst (λ z → Global.image z ≡ true) eq (Global.complete (expand xs) (expand-valid xs ok))
