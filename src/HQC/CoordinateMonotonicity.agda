{-# OPTIONS --safe --without-K #-}
-- Guarded one-coordinate monotonicity for independent fixed-weight sources.
-- Related: Theorem 6 of https://eprint.iacr.org/2026/461.
open import Data.Nat.Base using (ℕ; suc)
module HQC.CoordinateMonotonicity (predN : ℕ) where

open import Data.Nat.Base using (_≤_; _<_; _*_)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin)
import Data.Rational.Base
open import Probability.ParityBias using (numerator; denominator; theorem-6; bias-positive)
open import Probability.ParityOrder using (cross-bias→probability)
import HQC.CoordinateFiveSource predN as C₀
import HQC.CoordinateFiveSource (suc predN) as C₁

n = suc predN

module Result (a₁ b₁ a₂ b₂ r : ℕ)
  (ha₁ : a₁ ≤ n) (hb₁ : b₁ ≤ n) (ha₂ : a₂ ≤ n) (hb₂ : b₂ ≤ n) (he : suc r ≤ n)
  (positive-a₁ : 1 ≤ a₁) (positive-b₁ : 1 ≤ b₁) (positive-a₂ : 1 ≤ a₂) (positive-b₂ : 1 ≤ b₂)
  (sparse₁ : 2 * (a₁ * b₁) < n) (sparse₂ : 2 * (a₂ * b₂) < n) (sparse-error : 2 * suc r < n) where

  module P = C₀.NormalizedBias a₁ b₁ a₂ b₂ r ha₁ hb₁ ha₂ hb₂ he
  module Q = C₁.NormalizedBias a₁ b₁ a₂ b₂ r
    (N.m≤n⇒m≤1+n ha₁) (N.m≤n⇒m≤1+n hb₁) (N.m≤n⇒m≤1+n ha₂)
    (N.m≤n⇒m≤1+n hb₂) (N.m≤n⇒m≤1+n he)

  -- Coordinates may be chosen independently at the two lengths.
  decreasing : ∀ (i : Fin n) (j : Fin (suc n)) → Q.probability j Data.Rational.Base.< P.probability i
  decreasing i j = cross-bias→probability
    (numerator n a₁ a₂ b₂ b₁ (suc r)) (numerator (suc n) a₁ a₂ b₂ b₁ (suc r))
    (denominator n a₁ a₂ b₂ b₁ (suc r)) (denominator (suc n) a₁ a₂ b₂ b₁ (suc r))
    (P.probability i) (Q.probability j)
    (theorem-6 n a₁ a₂ b₂ b₁ (suc r) positive-a₁ positive-a₂ positive-b₂ positive-b₁ sparse₁ sparse₂ sparse-error)
    (P.normalized-bias i (N.<⇒≤ (bias-positive n a₁ b₁ positive-a₁ ha₁ sparse₁))
      (N.<⇒≤ (bias-positive n a₂ b₂ positive-a₂ ha₂ sparse₂)) (N.<⇒≤ sparse-error))
    (Q.normalized-bias j (N.<⇒≤ (bias-positive (suc n) a₁ b₁ positive-a₁ (N.m≤n⇒m≤1+n ha₁) (N.<-trans sparse₁ (N.n<1+n n))))
      (N.<⇒≤ (bias-positive (suc n) a₂ b₂ positive-a₂ (N.m≤n⇒m≤1+n ha₂) (N.<-trans sparse₂ (N.n<1+n n))))
      (N.<⇒≤ (N.<-trans sparse-error (N.n<1+n n))))
