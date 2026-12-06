{-# OPTIONS --safe --without-K #-}
-- Connect a cyclic-product coordinate to the nonnegative parity-bias
-- numerator used in Theorems 5 and 6 of ePrint 2026/461.
-- https://eprint.iacr.org/2026/461
open import Data.Nat.Base using (ℕ; suc)
module HQC.CoordinateBias (predN : ℕ) where

import HQC.ErrorCoordinates predN as EC
open import Coding.Binary using (Word)
import Coding.Krawtchouk as K
open import Coding.HypergeometricBias using (nonnegative-bias)
open import Probability.ParityBias using (bias-num)
open import Probability.ParityMonotone using (odd-terms)
open import Probability.FixedWeight using (weight; weight-permute; choose)
open import Data.Nat.Base using (_≤_; _*_; _≡ᵇ_)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (if_then_else_)
open import Data.Integer.Base using (ℤ; +_; 0ℤ)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; sym; cong; subst)

n = suc predN

signed-coordinate : Word n → Fin n → ℕ → ℤ
signed-coordinate x i b = K.total n (λ r → if weight r ≡ᵇ b then K.ε (EC.Shift.F.act x r i) else 0ℤ)

coordinate-bias : ∀ x i b → 2 * odd-terms n (weight x) b ≤ choose n b →
  signed-coordinate x i b ≡ + (bias-num n (weight x) b)
coordinate-bias x i b nonnegative = trans as-character
  (trans (nonnegative-bias reflected b premise) (cong (λ w → + (bias-num n w b)) same-weight))
  where
  reflected : Word n
  reflected j = x (EC.Shift.shift j i)
  same-weight : weight reflected ≡ weight x
  same-weight = weight-permute (EC.reflect i) x
  premise : 2 * odd-terms n (weight reflected) b ≤ choose n b
  premise = subst (λ w → 2 * odd-terms n w b ≤ choose n b) (sym same-weight) nonnegative
  as-character : signed-coordinate x i b ≡ K.character reflected b
  as-character = K.total-cong n (λ r → cong (λ bit → if weight r ≡ᵇ b then K.ε bit else 0ℤ)
    (trans (EC.coordinate x r i) (sym (K.dot-odd reflected r))))
