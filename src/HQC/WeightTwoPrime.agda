{-# OPTIONS --safe --without-K #-}
-- For prime n, every nonzero d generates ℤ/nℤ: if d·b ≡ 1, then
-- j = (j·b)·d. Hence (Xᵃ + Xᵇ)·r ≠ 0 for all a ≠ b and 0 < |r| < n
-- (`product-weight`).
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Primality using (Prime)
open import Modular.Base using (modulus)
module HQC.WeightTwoPrime (s : ℕ) (prime : Prime (modulus s)) where

open import Data.Fin.Base as F using (Fin; toℕ)
import Data.Fin.Properties as FP
open import Data.Nat.Base as N using (_*_; _%_; _<_)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (%-distribˡ-*)
import Data.Nat.DivMod
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_; refl; sym; trans; cong)
import Prime.Field s prime as Field
import Fourier.CyclicGroup (N.suc s) as Cyclic
open import Coding.Binary using (Word)
open import Probability.FixedWeight using (weight)
open import HQC.WeightTwoProducts (N.suc s) public

private
  p = modulus s

  nonzero : ∀ (d : Fin p) → d ≢ F.zero → ¬ (toℕ d % p ≡ 0)
  nonzero d d≢0 eq = d≢0 (FP.toℕ-injective (trans (sym (Cyclic.small d)) eq))

-- Every nonzero residue generates ℤ/pℤ.
generates : ∀ d → d ≢ F.zero → Generates d
generates d d≢0 j = toℕ j * b , FP.toℕ-injective (begin
  toℕ (Cyclic.wrap (toℕ j * b * toℕ d))  ≡⟨ Cyclic.repr (toℕ j * b * toℕ d) ⟩
  (toℕ j * b * toℕ d) % p                 ≡⟨ cong (_% p) (NP.*-assoc (toℕ j) b (toℕ d)) ⟩
  (toℕ j * (b * toℕ d)) % p               ≡⟨ %-distribˡ-* (toℕ j) (b * toℕ d) p ⟩
  (toℕ j % p * ((b * toℕ d) % p)) % p     ≡⟨ cong (λ z → (toℕ j % p * (z % p)) % p) (NP.*-comm b (toℕ d)) ⟩
  (toℕ j % p * ((toℕ d * b) % p)) % p     ≡⟨ cong (λ z → (toℕ j % p * z) % p) inverse ⟩
  (toℕ j % p * 1) % p                     ≡⟨ cong (_% p) (NP.*-identityʳ (toℕ j % p)) ⟩
  toℕ j % p % p                           ≡⟨ Data.Nat.DivMod.m%n%n≡m%n (toℕ j) p ⟩
  toℕ j % p                               ≡⟨ Cyclic.small j ⟩
  toℕ j                                   ∎)
  where
  open E.≡-Reasoning
  cert = Field.nonzero-inverse (toℕ d) (λ eq → nonzero d d≢0 eq)
  b = proj₁ cert
  inverse : (toℕ d * b) % p ≡ 1
  inverse = proj₂ cert

private
  difference-nonzero : ∀ a b → a ≢ b → difference a b ≢ F.zero
  difference-nonzero a b a≢b eq = a≢b (sym (trans (sym (identityʳ′ b)) (trans (E.cong (b ⊕′_) (sym eq)) (back a b))))
    where
    open Cyclic using () renaming (_⊕_ to _⊕′_)
    identityʳ′ : ∀ x → x ⊕′ F.zero ≡ x
    identityʳ′ x = FP.toℕ-injective (trans (Cyclic.repr (toℕ x N.+ 0)) (trans (cong (_% p) (NP.+-identityʳ (toℕ x))) (Cyclic.small x)))
    back : ∀ a b → b ⊕′ difference a b ≡ a
    back a b = trans (sym (Cyclic.assoc b (Cyclic.neg b) a))
      (trans (cong (_⊕′ a) (trans (Cyclic.comm b (Cyclic.neg b)) (Cyclic.inv b)))
        (trans (Cyclic.comm F.zero a) (identityʳ′ a)))

-- At prime length, (Xᵃ + Xᵇ)·r has positive weight for a ≠ b and 0 < |r| < p.
prime-product-weight : ∀ a b (r : Word p) → a ≢ b → 0 < weight r → weight r < p →
  0 < weight (pair a b · r)
prime-product-weight a b r a≢b = product-weight a b r (generates _ (difference-nonzero a b a≢b))
