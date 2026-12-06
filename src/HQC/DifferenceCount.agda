{-# OPTIONS --safe --without-K #-}
-- Count distinct HQC error differences by their component tuples.
-- Related: Lemma 4 of https://eprint.iacr.org/2025/648.
open import Data.Nat.Base using (ℕ; suc)
module HQC.DifferenceCount (predN w wr : ℕ) where

open import Data.Bool.Base using (Bool; true; _∧_; _xor_)
import Data.Bool.Properties as B
open import Data.Nat.Base using (_≤_; _≡ᵇ_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup; tabulate)
import Data.Vec.Properties as VP
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.List.Relation.Unary.Any using (Any; any?; satisfied)
open import Data.List.Membership.Propositional using (lose)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (Dec; yes; no; does; _×?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Finite using (Finite; bool; vectors≡; product)
open import Probability.FixedWeight using (weight; count)
open import Probability.TupleImages using (valid; module Bound)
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

witness? : ∀ y → Dec (Any (λ xs → valid component xs ≡ true × difference xs ≡ y) (Finite.elements T))
witness? y = any? (λ xs → B._≟_ (valid component xs) true ×? VP.≡-dec B._≟_ (difference xs) y) (Finite.elements T)

image : WordVec → Bool
image y = does (witness? y)

covered : ∀ y → image y ≡ true → Σ Tuple (λ xs → valid component xs ≡ true × difference xs ≡ y)
covered y eq with witness? y
... | yes hit = satisfied hit
... | no _ with () ← eq

-- Every explicitly supplied valid tuple is included in the decision.
complete : ∀ xs → valid component xs ≡ true → image (difference xs) ≡ true
complete xs ok with witness? (difference xs)
... | yes _ = refl
... | no miss = ⊥-elim (miss (lose (Finite.listed T xs) (ok , refl)))

module Estimate = Bound W W 10 component difference image

-- The image has at most the product of the ten fixed-weight input counts.
cardinality : count image (Finite.elements W) ≤ product W (λ i → count (component i) (Finite.elements W))
cardinality = Estimate.image-bound covered

open import Data.Nat.Base using (_*_; _^_)
open import Relation.Binary.PropositionalEquality using (subst)
open import Probability.WordEnumeration using (weight-count)
open import Probability.FixedWeight using (choose)

binomial-product : count image (Finite.elements W) ≤ product W (λ i → choose n (lookup parameters i))
binomial-product = subst (count image (Finite.elements W) ≤_)
  (Estimate.product-cong (λ i → weight-count n (lookup parameters i))) cardinality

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
