{-# OPTIONS --safe --without-K #-}
-- Product of nonpivot block counts with a fibrewise pivot lower bound.
module HQC.Model2ContextProduct where

open import Data.Nat.Base using (ℕ; _*_; _∸_; _≤_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; not; _∧_)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; filterᵇ; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Vec.Base using (Vec)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary.Decidable using (Dec; does)
open import Probability.FixedWeight using (count; total)
import Probability.Finite as F
import Probability.TupleImages as Tuples
open import Probability.Characters using (length-filterᵇ)
import HQC.Model2PivotCount as Pivot

module Selected {A : Set} (FA : F.Finite (P.setoid A)) (k : ℕ)
  (q : Fin k → A → Bool) where
  Ctx = Vec A k
  all = F.Finite.elements (F.vectors≡ FA k)
  selected : List Ctx
  selected = filterᵇ (Tuples.valid q) all

  module Product = Tuples.Bound FA (F.vectors≡ FA k) k q (λ v → v) (Tuples.valid q)

  selected-count : length selected ≡ F.product FA (λ i → count (q i) (F.Finite.elements FA))
  selected-count = trans (length-filterᵇ (Tuples.valid q) all) Product.input-count

  -- q describes the correct/wrong and shell conditions at nonpivot blocks.
  -- The pivot exclusion may depend on the complete selected context.
  bound : ∀ {X Y : Set} (xs : Ctx → List X)
    (wrong excluded : Ctx → X → Bool) (output : Ctx → X → Y)
    (_≟_ : (a b : Y) → Dec (a ≡ b)) (L A′ : ℕ) →
    (∀ c → c ∈ selected → L ≤ count (wrong c) (xs c)) →
    (∀ c → c ∈ selected → ∀ x y → (excluded c x ∧ wrong c x) ≡ true →
      (excluded c y ∧ wrong c y) ≡ true → output c x ≡ output c y) →
    (∀ c → c ∈ selected → ∀ y → count (λ x → wrong c x ∧ does (output c x ≟ y)) (xs c) ≤ A′) →
    F.product FA (λ i → count (q i) (F.Finite.elements FA)) * (L ∸ A′) ≤
    total (λ c → count (λ x → not (excluded c x) ∧ wrong c x) (xs c)) selected
  bound xs wrong excluded output _≟_ L A′ lower unique fibres = N.≤-trans
    (N.≤-reflexive (cong (_* (L ∸ A′)) (sym selected-count)))
    (Pivot.uniform-contexts-on selected xs wrong excluded output _≟_ L A′ lower unique fibres)

  private
    product-mono : ∀ {j} (a b : Fin j → ℕ) → (∀ i → a i ≤ b i) →
      F.product FA a ≤ F.product FA b
    product-mono {Data.Nat.Base.zero} a b le = N.≤-refl
    product-mono {Data.Nat.Base.suc j} a b le = N.*-mono-≤ (le Data.Fin.Base.zero)
      (product-mono (λ i → a (Data.Fin.Base.suc i)) (λ i → b (Data.Fin.Base.suc i)) (λ i → le (Data.Fin.Base.suc i)))

  -- A separate lower count per nonpivot block may be used. This is the
  -- fixed-profile product of the V and L kernels with the pivot kernel W.
  bound-with-block-lowers : ∀ {X Y : Set} (xs : Ctx → List X)
    (wrong excluded : Ctx → X → Bool) (output : Ctx → X → Y)
    (_≟_ : (a b : Y) → Dec (a ≡ b)) (L A′ : ℕ) (block-lower : Fin k → ℕ) →
    (∀ i → block-lower i ≤ count (q i) (F.Finite.elements FA)) →
    (∀ c → c ∈ selected → L ≤ count (wrong c) (xs c)) →
    (∀ c → c ∈ selected → ∀ x y → (excluded c x ∧ wrong c x) ≡ true →
      (excluded c y ∧ wrong c y) ≡ true → output c x ≡ output c y) →
    (∀ c → c ∈ selected → ∀ y → count (λ x → wrong c x ∧ does (output c x ≟ y)) (xs c) ≤ A′) →
    F.product FA block-lower * (L ∸ A′) ≤
    total (λ c → count (λ x → not (excluded c x) ∧ wrong c x) (xs c)) selected
  bound-with-block-lowers xs wrong excluded output _≟_ L A′ block-lower block-bounds lower unique fibres =
    N.≤-trans (N.*-monoˡ-≤ (L ∸ A′) (product-mono block-lower _ block-bounds))
      (bound xs wrong excluded output _≟_ L A′ lower unique fibres)
