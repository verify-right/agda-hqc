{-# OPTIONS --safe --without-K #-}
-- Count distinct HQC error differences by their component tuples.
-- Related: Lemma 4 of https://eprint.iacr.org/2025/648.
open import Data.Nat.Base using (ℕ; suc)
module HQC.DifferenceCount (predN w wr : ℕ) where

open import Data.Bool.Base using (Bool; _xor_)
open import Data.Nat.Base using (_≤_; _≡ᵇ_)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup; tabulate)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Probability.Finite using (Finite; bool; vectors≡; product)
open import Probability.FixedWeight using (weight; count)
open import Probability.TupleImages using (module Enumerated)
import HQC.PKE as P

n = suc predN
WordVec = Vec Bool n
Tuple = Vec WordVec 10
W = vectors≡ bool n
T = vectors≡ W 10
module Core = P.Core predN (λ (i : Fin n) → i)

-- Four secret words and six ephemeral/error words occur in two samples.
parameters : Vec ℕ 10
parameters = w ∷ w ∷ wr ∷ wr ∷ wr ∷ w ∷ w ∷ wr ∷ wr ∷ wr ∷ []
component : Fin 10 → WordVec → Bool
component i x = weight (lookup x) ≡ᵇ lookup parameters i

-- The XOR of two actual, unprojected HQC noise words.
difference : Tuple → WordVec
difference (x ∷ y ∷ r₁ ∷ r₂ ∷ e ∷ x′ ∷ y′ ∷ r₁′ ∷ r₂′ ∷ e′ ∷ []) =
  tabulate (λ i → Core.noise (lookup x) (lookup y) (lookup r₁) (lookup r₂) (lookup e) i xor
                    Core.noise (lookup x′) (lookup y′) (lookup r₁′) (lookup r₂′) (lookup e′) i)

module Image = Enumerated W W 10 component difference
open Image using (witness?; image; covered; complete; cardinality) public

open import Data.Nat.Base using (_*_; _^_)
open import Relation.Binary.PropositionalEquality using (subst)
open import Probability.WordEnumeration using (weight-count)
open import Probability.FixedWeight using (choose)

binomial-product : count image (Finite.elements W) ≤ product W (λ i → choose n (lookup parameters i))
binomial-product = subst (count image (Finite.elements W) ≤_)
  (Image.Estimate.product-cong (λ i → weight-count n (lookup parameters i))) cardinality

open import Data.Nat.Tactic.RingSolver using (solve-∀)

private
  product-identity : ∀ a b → product W (λ i → lookup (a ∷ a ∷ b ∷ b ∷ b ∷ a ∷ a ∷ b ∷ b ∷ b ∷ []) i) ≡ a ^ 4 * b ^ 6
  product-identity a b = arith a b
    where
    arith : ∀ a b → a * (a * (b * (b * (b * (a * (a * (b * (b * (b * 1))))))))) ≡
      (a * (a * (a * (a * 1)))) * (b * (b * (b * (b * (b * (b * 1))))))
    arith = solve-∀

-- Lemma 4's component-count bound, before its logarithmic estimate.
lemma-4-count : count image (Finite.elements W) ≤ choose n w ^ 4 * choose n wr ^ 6
lemma-4-count = subst (count image (Finite.elements W) ≤_) (product-identity (choose n w) (choose n wr)) binomial-product
