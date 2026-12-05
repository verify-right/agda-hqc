{-# OPTIONS --safe --cubical-compatible #-}
module HQC.Moments where

open import HQC.Byte
open import HQC.Field using (ring; inverse-law; Distinct)
import Coding.HammingDistance _≟_ as HD
import Algebra.Bundles as A
module R = A.CommutativeRing ring
import Algebra.Properties.CommutativeSemigroup R.+-commutativeSemigroup as Add
import Algebra.Properties.CommutativeSemigroup R.*-commutativeSemigroup as Mul
import Algebra.Properties.CommutativeMonoid.Mult R.*-commutativeMonoid as M
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Vec.Base using (Vec; []; _∷_; lookup; replicate; zipWith)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Fin.Base as F using (Fin)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Nullary.Decidable using (yes; no)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)

infixr 8 _^_
_^_ : Byte → ℕ → Byte
x ^ j = j M.× x

-- The number of nonzero bytes.
weight : ∀ {n} → Vec Byte n → ℕ
weight = HD.weight 0𝔽

moment : ∀ {n} → Vec Byte n → Vec Byte n → ℕ → Byte
moment [] [] j = 0𝔽
moment (x ∷ xs) (a ∷ as) j = (a ⊗ (x ^ j)) ⊕ moment xs as j

-- Eliminate one column of a Vandermonde matrix: M[j+1] - b M[j].
-- In characteristic two, subtraction is addition.
filterAt : ∀ {n} → Byte → Vec Byte n → Vec Byte n → Vec Byte n
filterAt b xs as = zipWith (λ x a → a ⊗ (x ⊕ b)) xs as

private
  distribute : ∀ a x b u → (a ⊗ (x ⊕ b)) ⊗ u ≡ (a ⊗ (x ⊗ u)) ⊕ (b ⊗ (a ⊗ u))
  distribute a x b u rewrite R.*-assoc a (x ⊕ b) u | R.distribʳ u x b
    | R.distribˡ a (x ⊗ u) (b ⊗ u) | Mul.x∙yz≈y∙xz a b u = refl

filter-moment : ∀ {n} b (xs as : Vec Byte n) j →
  moment xs (filterAt b xs as) j ≡ moment xs as (suc j) ⊕ (b ⊗ moment xs as j)
filter-moment b [] [] j = sym (trans (cong (0𝔽 ⊕_) (R.zeroʳ b)) (R.+-identityˡ 0𝔽))
filter-moment b (x ∷ xs) (a ∷ as) j rewrite distribute a x b (x ^ j)
  | filter-moment b xs as j | R.distribˡ b (a ⊗ (x ^ j)) (moment xs as j) =
  Add.medial (a ⊗ (x ^ suc j)) (b ⊗ (a ⊗ (x ^ j))) (moment xs as (suc j)) (b ⊗ moment xs as j)

filter-weight : ∀ {n} b (xs as : Vec Byte n) → weight (filterAt b xs as) ≤ weight as
filter-weight b [] [] = z≤n
filter-weight b (x ∷ xs) (a ∷ as) with a ≟ 0𝔽
... | yes refl rewrite R.zeroˡ (x ⊕ b) = filter-weight b xs as
... | no _ with (a ⊗ (x ⊕ b)) ≟ 0𝔽
...   | yes _ = N.m≤n⇒m≤1+n (filter-weight b xs as)
...   | no  _ = s≤s (filter-weight b xs as)

cancel-factor : ∀ a x → x ≢ 0𝔽 → a ⊗ x ≡ 0𝔽 → a ≡ 0𝔽
cancel-factor a x nz ax = trans (sym (R.*-identityʳ a))
  (trans (cong (a ⊗_) (sym (inverse-law x nz)))
  (trans (sym (R.*-assoc a x (inverse x)))
  (trans (cong (_⊗ inverse x) ax) (R.zeroˡ (inverse x)))))

moment-zero : ∀ {n} (xs : Vec Byte n) j → moment xs (replicate n 0𝔽) j ≡ 0𝔽
moment-zero [] j = refl
moment-zero (x ∷ xs) j rewrite R.zeroˡ (x ^ j) | moment-zero xs j = refl

private
  filtered-zero : ∀ {n} b (xs as : Vec Byte n) → (∀ i → lookup xs i ⊕ b ≢ 0𝔽) →
    filterAt b xs as ≡ replicate n 0𝔽 → as ≡ replicate n 0𝔽
  filtered-zero b [] [] nz eq = refl
  filtered-zero b (x ∷ xs) (a ∷ as) nz eq = cong₂ _∷_
    (cancel-factor a (x ⊕ b) (nz F.zero) (cong Data.Vec.Base.head eq))
    (filtered-zero b xs as (λ i → nz (F.suc i)) (cong Data.Vec.Base.tail eq))

  drop-zero : ∀ x u → (0𝔽 ⊗ x) ⊕ u ≡ u
  drop-zero x u = trans (cong (_⊕ u) (R.zeroˡ x)) (R.+-identityˡ u)

-- Any initial segment containing at least as many moments as nonzero
-- coefficients determines whether this weighted sum of point masses is zero.
sparse-zero : ∀ {n} (xs as : Vec Byte n) → Distinct xs → ∀ b → weight as ≤ b →
  (∀ j → j < b → moment xs as j ≡ 0𝔽) → as ≡ replicate n 0𝔽
sparse-zero [] [] ds b bound van = refl
sparse-zero (x ∷ xs) (a ∷ as) (sep , ds) b bound van with a ≟ 0𝔽
... | yes refl = cong (0𝔽 ∷_) (sparse-zero xs as ds b bound
       (λ j lt → trans (sym (drop-zero (x ^ j) (moment xs as j))) (van j lt)))
... | no nz with b | bound
...   | suc k | s≤s rest = cong₂ _∷_ head-zero tail-zero
  where
  full = x ∷ xs
  word = a ∷ as
  filtered : ∀ j → j < k → moment xs (filterAt x xs as) j ≡ 0𝔽
  filtered j lt = trans (sym (drop-zero (x ^ j) (moment xs (filterAt x xs as) j)))
    (trans (cong (λ v → (v ⊗ (x ^ j)) ⊕ moment xs (filterAt x xs as) j)
      (sym (trans (cong (a ⊗_) (R.-‿inverseʳ x)) (R.zeroʳ a))))
    (trans (filter-moment x full word j)
    (trans (cong₂ _⊕_ (van (suc j) (s≤s lt)) (trans (cong (x ⊗_) (van j (N.m≤n⇒m≤1+n lt))) (R.zeroʳ x))) refl)))
  tail-zero = filtered-zero x xs as sep (sparse-zero xs (filterAt x xs as) ds k
    (N.≤-trans (filter-weight x xs as) rest) filtered)
  head-zero : a ≡ 0𝔽
  head-zero = trans (sym (R.*-identityʳ a)) (trans (sym (R.+-identityʳ (a ⊗ 1𝔽)))
    (trans (cong ((a ⊗ 1𝔽) ⊕_) (sym (trans (cong (λ v → moment xs v 0) tail-zero) (moment-zero xs 0))))
           (van 0 (s≤s z≤n))))

-- For a cyclic code the first check uses alpha, so the first available
-- moment has index one. A nonzero node lets us remove that extra factor.
positive-sparse-zero : ∀ {n} (xs as : Vec Byte n) → Distinct xs →
  (∀ i → lookup xs i ≢ 0𝔽) → ∀ b → weight as ≤ b →
  (∀ j → j < b → moment xs as (suc j) ≡ 0𝔽) → as ≡ replicate n 0𝔽
positive-sparse-zero xs as ds nz b bound van = filtered-zero 0𝔽 xs as
  (λ i eq → nz i (trans (sym (R.+-identityʳ (lookup xs i))) eq))
  (sparse-zero xs (filterAt 0𝔽 xs as) ds b (N.≤-trans (filter-weight 0𝔽 xs as) bound)
    (λ j lt → trans (filter-moment 0𝔽 xs as j)
      (trans (cong₂ _⊕_ (van j lt) (R.zeroˡ (moment xs as j))) refl)))
