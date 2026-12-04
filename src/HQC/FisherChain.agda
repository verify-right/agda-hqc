{-# OPTIONS --safe --without-K #-}
-- The error-weight model of Annechini, Barenghi and Pelosi, "On the
-- Decoding Failure Rate of HQC", ePrint 2026/795 (ISIT 2026),
-- https://eprint.iacr.org/2026/795, Propositions 1–4, in exact rational
-- arithmetic.
--
-- The model builds x·r₁ = Σ_{α ∈ supp x} X^α·r₁ one rotation at a time.
-- With t the sum of the first k rotations and y = |t|, the next rotation
-- meets supp t in u points and |t + X^α r₁| = y + ω_r − 2u (paper, Eq. 1).
-- Proposition 3 takes u to be Fisher's noncentral hypergeometric with odds
--   θ = p₁(1 − p₀) / (p₀(1 − p₁)),
-- where p₁ (Proposition 1) and p₀ (Proposition 2) are the probabilities that
-- the next rotation covers a point inside, respectively outside, supp t:
--   p₁ = Σ_{i odd} C(ω_r,i)·C(p−ω_r,k−i)·(ω_r−i) / ((p−k)·Σ_{i odd} C(ω_r,i)·C(p−ω_r,k−i)),
-- and p₀ the same over even i. The printed Proposition 2 sums from i = 1,
-- which omits i = 0; for k = 1 its denominator is then zero (`literal-p₀`).
-- We read the sum from i = 0, as the proof of Proposition 2 requires.
--
-- Everything is a ratio of natural numbers. With p₁ = N₁/((p−k)D₁) and
-- p₀ = N₀/((p−k)D₀), θ = A/B for A = N₁((p−k)D₀ − N₀), B = N₀((p−k)D₁ − N₁),
-- and the Fisher weights are multiplied by B^m (m = min(y, ω_r)) to stay in ℕ.
-- `ratio a 0 = 0` makes every function total; the model is only meaningful
-- when the denominators are positive.
--
-- This module defines the model only. HQC.ProductCounterexamples compares
-- it with the exact law of x·r₁.
module HQC.FisherChain where

open import Data.Bool.Base using (Bool; if_then_else_; _∧_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _⊓_; _≤ᵇ_; _≡ᵇ_)
open import Data.Nat.Combinatorics using (_C_)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_)
open import Data.List.Base using (List; []; _∷_; map; lookup; length)
open import Probability.FixedWeight using (odd; upto)

-- a/b, and 0 when b = 0.
ratio : ℕ → ℕ → ℚ
ratio a zero = 0ℚ
ratio a (suc b) = (+ a) / suc b

-- Σ_{i ≤ m} g(i) over the i with odd(i) = parity.
paritySum : Bool → (ℕ → ℕ) → ℕ → ℕ
paritySum parity g = upto (λ i → if odd i Data.Bool.Base.xor parity then 0 else g i)
  where import Data.Bool.Base

module Model (p ω-r : ℕ) where

  -- k rotations have been added: the number of ways the k rotation indices
  -- meet the ω_r indices covering a fixed point in exactly i places.
  ways : ℕ → ℕ → ℕ
  ways k i = if i ≤ᵇ k then (ω-r C i) * ((p ∸ ω-r) C (k ∸ i)) else 0

  -- D_parity and N_parity of the header (parity true = odd = p₁).
  D N : ℕ → Bool → ℕ
  D k parity = paritySum parity (ways k) ω-r
  N k parity = paritySum parity (λ i → ways k i * (ω-r ∸ i)) ω-r

  p₁ p₀ : ℕ → ℚ
  p₁ k = ratio (N k Bool.true) ((p ∸ k) * D k Bool.true)
    where import Data.Bool.Base as Bool
  p₀ k = ratio (N k Bool.false) ((p ∸ k) * D k Bool.false)
    where import Data.Bool.Base as Bool

  -- The printed Proposition 2: even i from 1, which drops the i = 0 term.
  literal-D₀ : ℕ → ℕ
  literal-D₀ k = D k Data.Bool.Base.false ∸ ways k 0
    where import Data.Bool.Base

  -- θ = A/B.
  A B : ℕ → ℕ
  A k = N k Bool.true * ((p ∸ k) * D k Bool.false ∸ N k Bool.false)
    where import Data.Bool.Base as Bool
  B k = N k Bool.false * ((p ∸ k) * D k Bool.true ∸ N k Bool.true)
    where import Data.Bool.Base as Bool

  -- Fisher's noncentral hypergeometric weight of overlap u given |t| = y,
  -- multiplied by B^m.
  fisher : ℕ → ℕ → ℕ → ℕ
  fisher k y u = if u ≤ᵇ m then (y C u) * ((p ∸ y) C (ω-r ∸ u)) * (A k ^ u) * (B k ^ (m ∸ u)) else 0
    where m = y ⊓ ω-r

  -- Proposition 3: ρ(u, y) after k rotations.
  ρ : ℕ → ℕ → ℕ → ℚ
  ρ k u y = ratio (fisher k y u) (upto (fisher k y) (y ⊓ ω-r))

  -- Laws of weights are lists indexed by 0, …, p.
  Law : Set
  Law = List ℚ

  at : Law → ℕ → ℚ
  at [] z = 0ℚ
  at (q ∷ qs) zero = q
  at (q ∷ qs) (suc z) = at qs z

  sumℚ : (ℕ → ℚ) → ℕ → ℚ
  sumℚ g zero = g 0
  sumℚ g (suc m) = sumℚ g m +ℚ g (suc m)

  tabulate : (ℕ → ℚ) → Law
  tabulate g = go (suc p) 0
    where
    go : ℕ → ℕ → Law
    go zero z = []
    go (suc c) z = g z ∷ go c (suc z)

  -- Proposition 4: Pr(T_{k+1} = z) = Σ_y Pr(T_k = y)·ρ((y + ω_r − z)/2, y).
  step : ℕ → Law → Law
  step k law = tabulate (λ z → sumℚ (λ y → sumℚ (λ u →
    if (y + ω-r) ≡ᵇ (z + 2 * u) then at law y *ℚ ρ k u y else 0ℚ) (y ⊓ ω-r)) p)

  -- T₀ = 0.
  start : Law
  start = tabulate (λ z → if z ≡ᵇ 0 then 1ℚ else 0ℚ)

  -- The law of T_ω, the model's law of |x·r₁| for |x| = ω.
  chain : ℕ → Law
  chain ω = go ω 0 start
    where
    go : ℕ → ℕ → Law → Law
    go zero k law = law
    go (suc c) k law = go c (suc k) (step k law)

-- Proposition 5: given |a| = y₁ and |b| = y₂, the paper takes |supp a ∩ supp b|
-- hypergeometric, so Pr(|a + b| = z) = Σ Pr(y₁)·Pr(y₂)·C(y₁,i)·C(p−y₁,y₂−i)/C(p,y₂)
-- with z = y₁ + y₂ − 2i. This is exact when b is uniform given its weight.
module Sum (p : ℕ) where
  open Model p 0 using (Law; at; sumℚ; tabulate)

  hypergeometric : ℕ → ℕ → ℕ → ℚ
  hypergeometric y₁ y₂ i = ratio ((y₁ C i) * ((p ∸ y₁) C (y₂ ∸ i))) (p C y₂)

  xorLaw : Law → Law → Law
  xorLaw law₁ law₂ = tabulate (λ z → sumℚ (λ y₁ → sumℚ (λ y₂ → sumℚ (λ i →
    if (y₁ + y₂ ≡ᵇ z + 2 * i) ∧ (i ≤ᵇ y₂) then at law₁ y₁ *ℚ (at law₂ y₂ *ℚ hypergeometric y₁ y₂ i) else 0ℚ)
    y₁) p) p)
