{-# OPTIONS --safe --without-K #-}
-- Sharper same-key difference count via even-weight shells.
-- Related: Theorem 1 of https://eprint.iacr.org/2025/648.
open import Data.Nat.Base using (ℕ; suc)
module HQC.SameKeyShellCount (predN w wr : ℕ) where

open import Data.Bool.Base using (Bool; true; _∧_)
open import Data.Nat.Base using (_≤_; _≡ᵇ_; _*_; _^_)
import Data.Nat.Properties as N
open import Data.Fin.Base as F using (Fin; zero; suc)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup; tabulate)
import Data.Vec.Properties as VP
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Coding.Binary using (_⊞_)
open import Probability.Finite using (Finite; product)
open import Probability.FixedWeight using (weight; count; choose; upto)
open import Probability.TupleImages using (valid; valid-at; module Enumerated)
open import Probability.WordEnumeration using (weight-count)
import Probability.EvenShells as ES
import HQC.DifferenceCount predN w wr as Global
import HQC.SameKeyDifferenceCount predN w wr as Same
import HQC.EncryptionEvents 0 predN (λ (i : Fin (suc predN)) → i) as EE

n = suc predN
WordVec = Global.WordVec
W = Global.W
Tuple = Vec WordVec 5

component : Fin 5 → WordVec → Bool
component zero x = weight (lookup x) ≡ᵇ w
component (suc zero) x = weight (lookup x) ≡ᵇ w
component (suc (suc i)) x = ES.union wr (lookup x)

output : Tuple → WordVec
output (x ∷ y ∷ d₁ ∷ d₂ ∷ dₑ ∷ []) =
  tabulate (Global.Core.noise (lookup x) (lookup y) (lookup d₁) (lookup d₂) (lookup dₑ))

module Image = Enumerated W W 5 component output
open Image using (image; complete; covered; cardinality) public

-- Component counts are bounded by two weight shells and three even unions.
limit : Fin 5 → ℕ
limit zero = choose n w
limit (suc zero) = choose n w
limit (suc (suc i)) = upto (λ j → choose n (2 * j)) wr

component-bound : ∀ i → count (component i) (Finite.elements W) ≤ limit i
component-bound zero = N.≤-reflexive (weight-count n w)
component-bound (suc zero) = N.≤-reflexive (weight-count n w)
component-bound (suc (suc i)) = ES.vector-union-count n wr

private
  product-mono : ∀ {k} (a b : Fin k → ℕ) → (∀ i → a i ≤ b i) → product W a ≤ product W b
  product-mono {Data.Nat.Base.zero} a b le = N.≤-refl
  product-mono {Data.Nat.Base.suc k} a b le = N.*-mono-≤ (le zero) (product-mono (λ i → a (suc i)) (λ i → b (suc i)) (λ i → le (suc i)))

open import Data.Nat.Tactic.RingSolver using (solve-∀)

private
  rearrange : ∀ a b → product W (λ i → lookup (a ∷ a ∷ b ∷ b ∷ b ∷ []) i) ≡ a ^ 2 * b ^ 3
  rearrange a b = arith a b
    where
    arith : ∀ a b → a * (a * (b * (b * (b * 1)))) ≡ (a * (a * 1)) * (b * (b * (b * 1)))
    arith = solve-∀

-- The shell-image bound is the combinatorial expression of Theorem 1.
cardinality-bound : count image (Finite.elements W) ≤ choose n w ^ 2 * (upto (λ j → choose n (2 * j)) wr) ^ 3
cardinality-bound = N.≤-trans cardinality
  (N.≤-trans (product-mono _ limit component-bound)
    (N.≤-reflexive (rearrange (choose n w) (upto (λ j → choose n (2 * j)) wr))))

open import Data.Bool.Base using (T; false; if_then_else_)
open import Relation.Binary.PropositionalEquality using (cong₂)
open import Probability.FixedWeight using (count-total)
open import Probability.Finite using (total-mono)

xorVec : WordVec → WordVec → WordVec
xorVec a b = tabulate (lookup a ⊞ lookup b)

compress : Same.Tuple → Tuple
compress (x ∷ y ∷ r₁ ∷ r₂ ∷ e ∷ s₁ ∷ s₂ ∷ f ∷ []) =
  x ∷ y ∷ xorVec r₁ s₁ ∷ xorVec r₂ s₂ ∷ xorVec e f ∷ []

private
  weight-eq : ∀ (a : WordVec) → (weight (lookup a) ≡ᵇ wr) ≡ true → weight (lookup a) ≡ wr
  weight-eq a eq = N.≡ᵇ⇒≡ (weight (lookup a)) wr (subst T (sym eq) tt)

  xor-shell : ∀ (a b : WordVec) → (weight (lookup a) ≡ᵇ wr) ≡ true → (weight (lookup b) ≡ᵇ wr) ≡ true →
    ES.union wr (lookup (xorVec a b)) ≡ true
  xor-shell a b aw bw = trans (ES.union-cong (λ i → VP.lookup∘tabulate (lookup a ⊞ lookup b) i) wr)
    (ES.pair-member (lookup a) (lookup b) wr (weight-eq a aw) (weight-eq b bw))

  pack-valid : ∀ x y a b c → component zero x ≡ true → component (suc zero) y ≡ true →
    ES.union wr (lookup a) ≡ true → ES.union wr (lookup b) ≡ true → ES.union wr (lookup c) ≡ true →
    valid component (x ∷ y ∷ a ∷ b ∷ c ∷ []) ≡ true
  pack-valid x y a b c px py pa pb pc rewrite px | py | pa | pb | pc = refl

  compressed-valid : ∀ xs → valid Same.component xs ≡ true → valid component (compress xs) ≡ true
  compressed-valid (x ∷ y ∷ r₁ ∷ r₂ ∷ e ∷ s₁ ∷ s₂ ∷ f ∷ []) ok =
    pack-valid x y (xorVec r₁ s₁) (xorVec r₂ s₂) (xorVec e f)
      (at zero) (at (suc zero))
      (xor-shell r₁ s₁ (at (suc (suc zero))) (at (suc (suc (suc (suc (suc zero)))))))
      (xor-shell r₂ s₂ (at (suc (suc (suc zero)))) (at (suc (suc (suc (suc (suc (suc zero))))))))
      (xor-shell e f (at (suc (suc (suc (suc zero))))) (at (suc (suc (suc (suc (suc (suc (suc zero)))))))))
    where
    at = valid-at Same.component (x ∷ y ∷ r₁ ∷ r₂ ∷ e ∷ s₁ ∷ s₂ ∷ f ∷ []) ok

  output-compress : ∀ xs → Same.difference xs ≡ output (compress xs)
  output-compress (x ∷ y ∷ r₁ ∷ r₂ ∷ e ∷ s₁ ∷ s₂ ∷ f ∷ []) =
    trans (Same.factorization x y r₁ r₂ e s₁ s₂ f)
      (VP.tabulate-cong (λ i → sym (EE.noise-cong (lookup x) (lookup y)
        (λ j → VP.lookup∘tabulate (lookup r₁ ⊞ lookup s₁) j)
        (λ j → VP.lookup∘tabulate (lookup r₂ ⊞ lookup s₂) j)
        (λ j → VP.lookup∘tabulate (lookup e ⊞ lookup f) j) i)))

-- Every actual same-key difference occurs in the shell image.
contained : ∀ y → Same.image y ≡ true → image y ≡ true
contained y yes with Same.covered y yes
... | xs , ok , eq = subst (λ z → image z ≡ true) (trans (sym (output-compress xs)) eq)
  (complete (compress xs) (compressed-valid xs ok))

-- Apply image inclusion and the shell-image count.
theorem-1-count : count Same.image (Finite.elements W) ≤ choose n w ^ 2 * (upto (λ j → choose n (2 * j)) wr) ^ 3
theorem-1-count = N.≤-trans count-inclusion cardinality-bound
  where
  point : ∀ y → (if Same.image y then 1 else 0) ≤ (if image y then 1 else 0)
  point y with Same.image y in eq
  ... | false = Data.Nat.Base.z≤n
  ... | true rewrite contained y eq = N.≤-refl
  count-inclusion : count Same.image (Finite.elements W) ≤ count image (Finite.elements W)
  count-inclusion = subst (_≤ count image (Finite.elements W)) (sym (count-total Same.image (Finite.elements W)))
    (N.≤-trans (total-mono point (Finite.elements W)) (N.≤-reflexive (sym (count-total image (Finite.elements W)))))
