{-# OPTIONS --safe --without-K #-}
-- A guarded redistribution step for the actual fixed-weight coordinate law.
-- Related: Theorem 5 of https://eprint.iacr.org/2026/461.
open import Data.Nat.Base using (ℕ; suc)
module HQC.CoordinateRedistribution (a m b w : ℕ) where

open import Data.Nat.Base using (_+_; _*_; _∸_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as N
import Data.Nat.Tactic.RingSolver as Solver
open import Data.Fin.Base using (Fin)
import Data.Rational.Base as Q
open import Relation.Binary.PropositionalEquality using (_≡_; subst₂)
open import Probability.ParityBias using (bias-num; numerator; denominator; bias-positive)
open import Probability.ParityMonotone using (odd-terms)
open import Probability.FixedWeight using (choose)
open import Probability.Redistribution using (step)
open import Probability.ParityOrder using (cross-bias→probability)
import HQC.CoordinateFiveSource (a + m) as C

A = suc a
n = suc (a + m)
B = suc (suc b)
W = suc w

module Result
  (sparse : 2 * (A * B) < n)
  (error-bound : 2 * (W + 2) ≤ n)
  (guard : (m ∸ A) * (m ∸ A) * (n ∸ 2 * W) <
    (n ∸ suc b) * (n ∸ suc b) * (n ∸ 2 * (W + 2))) where

  hB : B ≤ n
  hB = N.≤-trans (N.m≤n*m B (2 * A) {{Data.Nat.Base.>-nonZero (N.*-monoʳ-< 2 (s≤s z≤n))}})
    (N.≤-trans (N.≤-reflexive (reorder-product A B)) (N.<⇒≤ sparse))
    where
    reorder-product : ∀ x y → 2 * x * y ≡ 2 * (x * y)
    reorder-product = Solver.solve-∀
  hW : suc (w + 2) ≤ n
  hW = N.≤-trans (N.m≤n*m (W + 2) 2) error-bound

  A≤n : A ≤ n
  A≤n = N.m≤m+n A m
  B′≤n : suc b ≤ n
  B′≤n = N.≤-trans (N.n≤1+n (suc b)) hB
  W≤n : W ≤ n
  W≤n = N.≤-trans (N.m≤m+n W 2) hW
  W₂≤ : 2 * W ≤ n
  W₂≤ = N.≤-trans (N.*-monoʳ-≤ 2 (N.m≤m+n W 2)) error-bound

  sparse-after : 2 * (A * suc b) < n
  sparse-after = N.≤-<-trans (N.*-monoʳ-≤ 2 (N.*-monoʳ-≤ A (N.n≤1+n (suc b)))) sparse
  bias-before : 2 * odd-terms n A B ≤ choose n B
  bias-before = N.<⇒≤ (bias-positive n A B (s≤s z≤n) A≤n sparse)
  bias-after : 2 * odd-terms n A (suc b) ≤ choose n (suc b)
  bias-after = N.<⇒≤ (bias-positive n A (suc b) (s≤s z≤n) A≤n sparse-after)

  module Before = C.NormalizedBias A B A B w A≤n hB A≤n hB W≤n
  module After = C.NormalizedBias A (suc b) A (suc b) (w + 2) A≤n B′≤n A≤n B′≤n hW

  D₂ = bias-num n A B
  D₁ = bias-num n A (suc b)
  C₂ = choose n B
  C₁ = choose n (suc b)
  W₀ = n ∸ 2 * W
  W₁ = n ∸ 2 * (W + 2)

  cross : numerator n A A B B W * denominator n A A (suc b) (suc b) (W + 2) <
    numerator n A A (suc b) (suc b) (W + 2) * denominator n A A B B W
  cross = subst₂ _<_ (reorder n D₂ W₀ C₁) (reorder n D₁ W₁ C₂)
    (N.*-monoʳ-< n {{Data.Nat.Base.>-nonZero (s≤s z≤n)}}
      (step A m b W (s≤s z≤n) sparse error-bound guard))
    where
    reorder : ∀ n d w c → n * (d * d * w * (c * c)) ≡ (d * d * w) * (c * c * n)
    reorder = Solver.solve-∀

  -- A single guarded step strictly lowers the actual coordinate probability.
  decreasing : ∀ (i j : Fin n) → After.probability j Q.< Before.probability i
  decreasing i j = cross-bias→probability
    (numerator n A A B B W) (numerator n A A (suc b) (suc b) (W + 2))
    (denominator n A A B B W) (denominator n A A (suc b) (suc b) (W + 2))
    (Before.probability i) (After.probability j) cross
    (Before.normalized-bias i bias-before bias-before W₂≤)
    (After.normalized-bias j bias-after bias-after error-bound)
