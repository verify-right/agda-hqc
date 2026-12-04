{-# OPTIONS --safe --without-K #-}
-- Model 2 of Bitzer, Deneuville, Munisamy, Purtipli, Ritterhoff and
-- Wachter-Zeh, "HQC Beyond the Standard: Ciphertext Compression and
-- Refined DFR Analysis", ePrint 2025/2259 (EUROCRYPT 2026),
-- https://eprint.iacr.org/2025/2259, §3.1, by enumeration.
--
-- A product x·r (|x| = a, |r| = b, length n) is modelled by n independent
-- hypergeometric coordinates L₀, …, L_{n−1}, Pr(Lᵢ = j) ∝ C(a,j)·C(n−a,b−j),
-- conditioned on Σᵢ Lᵢ = ab and reduced mod 2. The error is t₁ + t₂ + r₃
-- with t₁, t₂ two independent such parity words and r₃ uniform of weight b.
--
-- This module is the model, not the law of actual cyclic products.
-- Masses are natural numbers; the probability of an outcome is its mass
-- divided by `total`.
open import Data.Nat.Base using (ℕ)
module HQC.Model2 (n a b : ℕ) where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.Nat.Base using (zero; suc; _+_; _*_; _∸_; _≤ᵇ_; _≡ᵇ_; _⊓_)
open import Data.Nat.Combinatorics using (_C_)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; map; concatMap; upTo; sum)
open import Coding.Binary using (Word; _⊞_)
open import Probability.FixedWeight using (weight; vectors; odd; cons; total)

-- Unnormalized hypergeometric mass of one coordinate.
h : ℕ → ℕ
h j = if j ≤ᵇ b then (a C j) * ((n ∸ a) C (b ∸ j)) else 0

-- Coordinate vectors (L₀, …, L_{k−1}) with entries 0, …, a ⊓ b, together
-- with their sum, their parity word and their unnormalized mass.
record Tuple (k : ℕ) : Set where
  field
    total-value : ℕ
    parity : Word k
    mass : ℕ
open Tuple

tuples : ∀ k → List (Tuple k)
tuples zero = record { total-value = 0 ; parity = λ () ; mass = 1 } ∷ []
tuples (suc k) = concatMap (λ j → map (extend j) (tuples k)) (upTo (suc (a ⊓ b)))
  where
  extend : ℕ → Tuple k → Tuple (suc k)
  extend j t = record { total-value = j + total-value t ; parity = cons (odd j) (parity t) ; mass = h j * mass t }

private
  same : ∀ {k} → Word k → Word k → Bool
  same u v = weight (u ⊞ v) ≡ᵇ 0

-- Mass of the parity word u under the conditioned model: Σ over coordinate
-- vectors with Σ Lᵢ = ab and parity u.
product-mass : Word n → ℕ
product-mass u = total (λ t → if (total-value t ≡ᵇ a * b) ∧ same (parity t) u then mass t else 0) (tuples n)

-- The normalizer Σ over all coordinate vectors with Σ Lᵢ = ab.
product-total : ℕ
product-total = total (λ t → if total-value t ≡ᵇ a * b then mass t else 0) (tuples n)

-- Mass of e = t₁ + t₂ + r₃; the probability is error-mass e / total.
error-mass : Word n → ℕ
error-mass e = total (λ u₁ → total (λ u₂ →
  product-mass u₁ * product-mass u₂ * (if weight (e ⊞ (u₁ ⊞ u₂)) ≡ᵇ b then 1 else 0)) (vectors n)) (vectors n)

total-mass : ℕ
total-mass = product-total * product-total * (n C b)
