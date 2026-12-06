{-# OPTIONS --safe --without-K #-}
-- Three independent fixed-weight sources at one retained HQC coordinate.
-- The signed count factors through the existing joint character law.
-- Lemma 2 of https://eprint.iacr.org/2026/461.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
module HQC.CoordinateNoiseBias (predN : ℕ) (i : Fin (suc predN)) where

import HQC.NoiseCharacters predN (λ (_ : Fin 1) → i) as N
import HQC.PKE as P
module Core = P.Core predN (λ (_ : Fin 1) → i)
open import Coding.Binary using (Word; Matrix; apply; tr; dot; dot-cong; dot-comm; zero; _⊞_)
import Coding.Krawtchouk as K
import Coding.SourceCharacters as S
open import Coding.HypergeometricBias using (nonnegative-bias)
open import Probability.ParityBias using (bias-num)
open import Probability.ParityMonotone using (odd-terms)
open import Probability.FixedWeight using (weight)
open import Data.Bool.Base using (true; false; _∧_; _xor_; if_then_else_)
open import Data.Nat.Base using (_≤_; _≡ᵇ_) renaming (_*_ to _*ℕ_)
open import Data.Integer.Base using (ℤ; +_; 0ℤ; 1ℤ; _*_)
import Data.Fin.Base as F
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

n = suc predN

private
  test : Word 1
  test _ = true

  row-kernel : ∀ (A : Matrix 1 n) b → S.kernel test A b ≡ K.character (A F.zero) b
  row-kernel A b = trans (sym (K.character-krawtchouk (apply (tr A) test) b))
    (K.total-cong n (λ r → cong (λ bit → if weight r ≡ᵇ b then K.ε bit else 0ℤ)
      (trans (dot-comm (apply (tr A) test) r)
        (trans (dot-cong r one-row) (dot-comm r (A F.zero))))))
    where
    simplify : ∀ b → (b ∧ true) xor false ≡ b
    simplify false = refl
    simplify true = refl
    one-row : ∀ j → apply (tr A) test j ≡ A F.zero j
    one-row j = simplify (A F.zero j)

  row-bias : ∀ (A : Matrix 1 n) b →
    2 *ℕ odd-terms n (weight (A F.zero)) b ≤ Probability.FixedWeight.choose n b →
    S.kernel test A b ≡ + (bias-num n (weight (A F.zero)) b)
  row-bias A b nonnegative = trans (row-kernel A b) (nonnegative-bias (A F.zero) b nonnegative)

-- The zero-offset sign is one. The final unit factor follows the
-- source-list product convention of NoiseCharacters.noise-character.
three-source-bias : ∀ x y k₁ k₂ kₑ →
  2 *ℕ odd-terms n (weight (N.X x F.zero)) k₂ ≤ Probability.FixedWeight.choose n k₂ →
  2 *ℕ odd-terms n (weight (N.Y y F.zero)) k₁ ≤ Probability.FixedWeight.choose n k₁ →
  2 *ℕ odd-terms n (weight (N.E F.zero)) kₑ ≤ Probability.FixedWeight.choose n kₑ →
  N.triples k₁ k₂ kₑ (λ r₁ r₂ e → K.ε (dot test (zero ⊞ Core.noise x y r₁ r₂ e))) ≡
    1ℤ * (+ (bias-num n (weight (N.X x F.zero)) k₂) *
      (+ (bias-num n (weight (N.Y y F.zero)) k₁) *
        (+ (bias-num n (weight (N.E F.zero)) kₑ) * 1ℤ)))
three-source-bias x y k₁ k₂ kₑ hx hy he = trans (N.noise-character x y k₁ k₂ kₑ zero test)
  (cong (1ℤ *_) (cong₂ _*_ (row-bias (N.X x) k₂ hx)
    (cong₂ _*_ (row-bias (N.Y y) k₁ hy) (cong (_* 1ℤ) (row-bias N.E kₑ he)))))
