{-# OPTIONS --safe --without-K #-}
-- Counting admissible pivot words after excluding one output fibre.
module HQC.Model2PivotCount where

open import Data.Nat.Base using (ℕ; _+_; _∸_; _≤_; z≤n)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; not; _∧_)
open import Data.List.Base using (List)
open import Relation.Binary.PropositionalEquality using (_≡_; subst)
open import Probability.FixedWeight using (count; count-split)
open import Probability.IncidenceSelection using (count-mono)

-- If excluded wrong words lie in a single fibre with at most A words,
-- at least L ∸ A wrong words remain. No distribution or independence is used.
admissible : ∀ {X : Set} (xs : List X) (wrong excluded fibre : X → Bool) (L A : ℕ) →
  L ≤ count wrong xs →
  (∀ x → (excluded x ∧ wrong x) ≡ true → fibre x ≡ true) →
  count fibre xs ≤ A →
  L ∸ A ≤ count (λ x → not (excluded x) ∧ wrong x) xs
admissible xs wrong excluded fibre L A lower included upper =
  N.m≤n+o⇒m∸n≤o L A (N.≤-trans lower
    (N.≤-trans (N.≤-reflexive (count-split excluded wrong xs))
      (N.+-monoˡ-≤ _ (N.≤-trans (count-mono _ _ xs included) upper))))

open import Data.Bool.Base using (false)
import Data.Bool.Properties as BP
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.List.Relation.Unary.Any using (any?; satisfied)
open import Relation.Nullary.Decidable using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; subst)
open import Probability.FixedWeight using (count-cong)
open import Probability.Finite using (count-absent)

-- A unique exceptional output need not be known in advance. Search the
-- finite candidate list: if an exception occurs its output names the fibre;
-- otherwise the excluded count is zero.
admissible-unique : ∀ {X Y : Set} (xs : List X) (wrong excluded : X → Bool)
  (output : X → Y) (_≟_ : (a b : Y) → Dec (a ≡ b)) (L A : ℕ) →
  L ≤ count wrong xs →
  (∀ x y → (excluded x ∧ wrong x) ≡ true → (excluded y ∧ wrong y) ≡ true → output x ≡ output y) →
  (∀ y → count (λ x → wrong x ∧ does (output x ≟ y)) xs ≤ A) →
  L ∸ A ≤ count (λ x → not (excluded x) ∧ wrong x) xs
admissible-unique xs wrong excluded output _≟_ L A lower unique fibre-bound
  with any? (λ x → (excluded x ∧ wrong x) BP.≟ true) xs
... | yes hit = admissible xs wrong excluded (λ x → wrong x ∧ does (output x ≟ output (proj₁ (satisfied hit)))) L A lower included (fibre-bound _)
  where
  pivot = proj₁ (satisfied hit)
  pivot-hit = proj₂ (satisfied hit)
  right-true : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  right-true {true} {true} _ = refl
  included : ∀ x → (excluded x ∧ wrong x) ≡ true → (wrong x ∧ does (output x ≟ output pivot)) ≡ true
  included x ex with output x ≟ output pivot
  ... | yes _ = trans (BP.∧-identityʳ (wrong x)) (right-true ex)
  ... | no ne = ⊥-elim (ne (unique x pivot ex pivot-hit))
... | no absent = N.m≤n+o⇒m∸n≤o L A (N.≤-trans lower
  (N.≤-trans (N.≤-reflexive (count-split excluded wrong xs))
    (N.+-monoˡ-≤ _ (subst (_≤ A) (sym zero-count) z≤n))))
  where
  test : ∀ b → does (b BP.≟ true) ≡ b
  test false = refl
  test true = refl
  zero-count : count (λ x → excluded x ∧ wrong x) xs ≡ 0
  zero-count = trans (sym (count-cong (λ x → test (excluded x ∧ wrong x)) xs))
    (count-absent (λ x → (excluded x ∧ wrong x) BP.≟ true) xs absent)

open import HQC.Byte using (Byte; 0𝔽; _≟_; isZero)
open import HQC.Field using (Distinct; isZero-sound)
import HQC.BMBarycentricPivot as Pivot
import HQC.BMBarycentricFailure as Failure
open import Data.Vec.Base using (Vec; _∷_; lookup)
open import Relation.Binary.PropositionalEquality using (_≢_)

module Barycentric {t : ℕ} (β : Byte) (nodes magnitudes : Vec Byte t)
  (distinct : Distinct (β ∷ nodes)) (βnz : β ≢ 0𝔽)
  (nonzero : ∀ i → lookup (β ∷ nodes) i ≢ 0𝔽)
  (active : ∀ i → lookup magnitudes i ≢ 0𝔽) where
  module P = Pivot.First β nodes magnitudes distinct βnz nonzero active

  count-pivots : ∀ {X : Set} (xs : List X) (wrong excluded : X → Bool)
    (output : X → Byte) (L A : ℕ) → L ≤ count wrong xs →
    (nz : ∀ x → (excluded x ∧ wrong x) ≡ true → output x ≢ 0𝔽) →
    (exceptional : ∀ x (ex : (excluded x ∧ wrong x) ≡ true) →
      P.For.C.D (output x) (nz x ex) ≡ 0𝔽) →
    (∀ y → count (λ x → wrong x ∧ does (output x ≟ y)) xs ≤ A) →
    L ∸ A ≤ count (λ x → not (excluded x) ∧ wrong x) xs
  count-pivots xs wrong excluded output L A lower nz exceptional fibres =
    admissible-unique xs wrong excluded output _≟_ L A lower
      (λ x y ex ey → P.unique (output x) (output y) (nz x ex) (nz y ey)
        (exceptional x ex) (exceptional y ey)) fibres

  -- For a candidate list whose outputs are nonzero, the exceptional test
  -- is the actual zero test on the barycentric leading coefficient.
  concrete-pivots : ∀ {X : Set} (xs : List X) (wrong : X → Bool)
    (output : X → Byte) (nz : ∀ x → output x ≢ 0𝔽) (L A : ℕ) →
    L ≤ count wrong xs →
    (∀ y → count (λ x → wrong x ∧ does (output x ≟ y)) xs ≤ A) →
    L ∸ A ≤ count (λ x → not (isZero (P.For.C.D (output x) (nz x))) ∧ wrong x) xs
  concrete-pivots xs wrong output nz L A lower fibres = admissible-unique xs wrong
    (λ x → isZero (P.For.C.D (output x) (nz x))) output _≟_ L A lower
    (λ x y ex ey → P.unique (output x) (output y) (nz x) (nz y)
      (isZero-sound (P.For.C.D (output x) (nz x)) (left-true ex))
      (isZero-sound (P.For.C.D (output y) (nz y)) (left-true ey))) fibres
    where
    left-true : ∀ {a b} → a ∧ b ≡ true → a ≡ true
    left-true {true} {true} _ = refl

  private
    zero-test-impossible : not (isZero 0𝔽) ≡ true → ⊥
    zero-test-impossible ()

  -- A candidate counted by the concrete test has a nonzero coefficient.
  test-nonzero : ∀ e (enz : e ≢ 0𝔽) →
    not (isZero (P.For.C.D e enz)) ≡ true → P.For.C.D e enz ≢ 0𝔽
  test-nonzero e enz passed eq = zero-test-impossible
    (subst (λ z → not (isZero z) ≡ true) eq passed)

  -- The checked finite BM theorem now applies directly to such a candidate.
  module ActualChoose (e : Byte) (enz : e ≢ 0𝔽)
    (passed : not (isZero (P.For.C.D e enz)) ≡ true) where
    module F = Failure.Case (β ∷ nodes) (e ∷ magnitudes) distinct nonzero (P.For.all-active e enz)
    module Result = F.ActualChoose (test-nonzero e enz passed)
    open Result public using (choose-fails)

open import Probability.FixedWeight using (total)
open import Probability.Finite using (total-mono)

-- Sum the lower bounds over arbitrary nonpivot contexts. The excluded output
-- may vary with the context, so no independence of the pivot test is needed.
contexts : ∀ {C X Y : Set} (cs : List C) (xs : C → List X)
  (wrong excluded : C → X → Bool) (output : C → X → Y)
  (_≟_ : (a b : Y) → Dec (a ≡ b)) (L A : C → ℕ) →
  (∀ c → L c ≤ count (wrong c) (xs c)) →
  (∀ c x y → (excluded c x ∧ wrong c x) ≡ true →
    (excluded c y ∧ wrong c y) ≡ true → output c x ≡ output c y) →
  (∀ c y → count (λ x → wrong c x ∧ does (output c x ≟ y)) (xs c) ≤ A c) →
  total (λ c → L c ∸ A c) cs ≤
  total (λ c → count (λ x → not (excluded c x) ∧ wrong c x) (xs c)) cs
contexts cs xs wrong excluded output _≟_ L A lower unique fibres = total-mono
  (λ c → admissible-unique (xs c) (wrong c) (excluded c) (output c) _≟_
    (L c) (A c) (lower c) (unique c) (fibres c)) cs

open import Data.List.Base using ([]; _∷_; length)
open import Relation.Binary.PropositionalEquality using (cong)

private
  constant-total : ∀ {C : Set} (cs : List C) a → total (λ _ → a) cs ≡ length cs Data.Nat.Base.* a
  constant-total [] a = refl
  constant-total (c ∷ cs) a = cong (a Data.Nat.Base.+_) (constant-total cs a)

-- If the same lower count applies in each nonpivot context, it multiplies
-- the number of contexts; the exceptional output may still vary by context.
uniform-contexts : ∀ {C X Y : Set} (cs : List C) (xs : C → List X)
  (wrong excluded : C → X → Bool) (output : C → X → Y)
  (_≟_ : (a b : Y) → Dec (a ≡ b)) (L A : ℕ) →
  (∀ c → L ≤ count (wrong c) (xs c)) →
  (∀ c x y → (excluded c x ∧ wrong c x) ≡ true →
    (excluded c y ∧ wrong c y) ≡ true → output c x ≡ output c y) →
  (∀ c y → count (λ x → wrong c x ∧ does (output c x ≟ y)) (xs c) ≤ A) →
  length cs Data.Nat.Base.* (L ∸ A) ≤
  total (λ c → count (λ x → not (excluded c x) ∧ wrong c x) (xs c)) cs
uniform-contexts cs xs wrong excluded output _≟_ L A lower unique fibres =
  N.≤-trans (N.≤-reflexive (sym (constant-total cs (L ∸ A))))
    (contexts cs xs wrong excluded output _≟_ (λ _ → L) (λ _ → A) lower unique fibres)

open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)

-- Only contexts in the selected list need satisfy the pivot hypotheses.
-- This is needed when other block positions are filtered by a fixed profile.
uniform-contexts-on : ∀ {C X Y : Set} (cs : List C) (xs : C → List X)
  (wrong excluded : C → X → Bool) (output : C → X → Y)
  (_≟_ : (a b : Y) → Dec (a ≡ b)) (L A : ℕ) →
  (∀ c → c ∈ cs → L ≤ count (wrong c) (xs c)) →
  (∀ c → c ∈ cs → ∀ x y → (excluded c x ∧ wrong c x) ≡ true →
    (excluded c y ∧ wrong c y) ≡ true → output c x ≡ output c y) →
  (∀ c → c ∈ cs → ∀ y → count (λ x → wrong c x ∧ does (output c x ≟ y)) (xs c) ≤ A) →
  length cs Data.Nat.Base.* (L ∸ A) ≤
  total (λ c → count (λ x → not (excluded c x) ∧ wrong c x) (xs c)) cs
uniform-contexts-on [] xs wrong excluded output _≟_ L A lower unique fibres = z≤n
uniform-contexts-on (c ∷ cs) xs wrong excluded output _≟_ L A lower unique fibres =
  N.+-mono-≤
    (admissible-unique (xs c) (wrong c) (excluded c) (output c) _≟_ L A
      (lower c (here refl)) (unique c (here refl)) (fibres c (here refl)))
    (uniform-contexts-on cs xs wrong excluded output _≟_ L A
      (λ x mem → lower x (there mem)) (λ x mem → unique x (there mem))
      (λ x mem → fibres x (there mem)))
