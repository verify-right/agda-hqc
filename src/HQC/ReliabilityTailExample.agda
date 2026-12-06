{-# OPTIONS --safe --without-K #-}
-- A valid error bound at threshold zero can be smaller than the capped
-- union bound at threshold one in Theorem 2 of ePrint 2026/656.
module HQC.ReliabilityTailExample where

open import Data.Nat.Base using (ℕ; _+_; _*_; _∸_; _^_; _⊓_; _<ᵇ_; _≡ᵇ_)
open import Data.Bool.Base using (Bool; false; true; _∧_; _∨_; _xor_)
open import Data.Vec.Base as V using ([]; _∷_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Fin.Base as F using ()
open import Probability.FixedWeight using (Vector; vectors; count; weight; total; choose; upto)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- The code is free in the first two positions and zero in the last two.
-- The unique nearest codeword copies the received first two bits.
wrong : Vector 4 → Bool
wrong e = e F.zero ∨ e (F.suc F.zero)

competitors : List (Vector 4)
competitors = V.lookup (true ∷ false ∷ false ∷ false ∷ []) ∷
              V.lookup (false ∷ true ∷ false ∷ false ∷ []) ∷
              V.lookup (true ∷ true ∷ false ∷ false ∷ []) ∷ []

closer : Vector 4 → Vector 4 → Bool
closer c e = weight (λ i → e i xor c i) <ᵇ weight e

union-count : ℕ → ℕ
union-count w = total (λ c → count (λ e → (weight e ≡ᵇ w) ∧ closer c e) (vectors 4)) competitors

-- Under a BSC with crossover 1/4 each error has mass 3^(4-w)/256.
error-mass raw-upper : ℕ
error-mass = upto (λ w → 3 ^ (4 ∸ w) * count (λ e → (weight e ≡ᵇ w) ∧ wrong e) (vectors 4)) 4
raw-upper = upto (λ w → 3 ^ (4 ∸ w) * (choose 4 w ⊓ union-count w)) 4

threshold-zero : error-mass ≡ 112
threshold-zero = refl

threshold-one : raw-upper ≡ 121
threshold-one = refl
