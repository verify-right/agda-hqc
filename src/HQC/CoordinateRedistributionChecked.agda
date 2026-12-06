{-# OPTIONS --safe --without-K #-}
-- Turn a checked redistribution certificate into a probability inequality.
module HQC.CoordinateRedistributionChecked where

open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _∸_)
open import Data.Bool.Base using (T)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Fin.Base using (Fin)
import Data.Rational.Base as Q
open import Probability.Redistribution using (conditions; conditions-sound)
import HQC.CoordinateRedistribution as C

module Result (a m wr δ : ℕ) (valid : T (conditions (suc a) m (suc wr) δ)) where
  guards = conditions-sound (suc a) m (suc wr) δ valid
  module Base = C a m (suc wr ∸ δ ∸ 2) (wr + 2 * δ)
  module Step = Base.Result
    (proj₁ guards) (proj₁ (proj₂ guards)) (proj₂ (proj₂ guards))

  -- The certificate checks every arithmetic hypothesis used in the step.
  decreasing : ∀ (i j : Fin (suc (a + m))) → Step.After.probability j Q.< Step.Before.probability i
  decreasing = Step.decreasing

open import Data.Nat.Base using (zero)
import Data.Nat.Tactic.RingSolver as Solver
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; subst)
import HQC.CoordinateFiveSource as Five


open import Data.Nat.Base using (_≤_; s≤s; pred)
import Data.Nat.Properties as N
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)

-- If at least three units remain before the first step, truncating by two
-- and taking the predecessor agrees with the next step's truncation.
weights-line-up : ∀ wr δ → 3 ≤ suc wr ∸ δ →
  suc (suc wr ∸ δ ∸ 2) ≡ suc (suc (suc wr ∸ suc δ ∸ 2))
weights-line-up wr δ enough = trans (local (suc wr ∸ δ) enough)
  (cong (λ z → suc (suc (z ∸ 2))) (N.pred[m∸n]≡m∸[1+n] (suc wr) δ))
  where
  local : ∀ x → 3 ≤ x → suc (x ∸ 2) ≡ suc (suc (pred x ∸ 2))
  local zero ()
  local (suc zero) (s≤s ())
  local (suc (suc zero)) (s≤s (s≤s ()))
  local (suc (suc (suc x))) _ = refl

-- Compose two checked steps when the truncated weights line up.
module TwoSteps (a m wr δ : ℕ)
  (first : T (conditions (suc a) m (suc wr) δ))
  (second : T (conditions (suc a) m (suc wr) (suc δ)))
  (enough : 3 ≤ suc wr ∸ δ) where

  module P = Result a m wr δ first
  module Q′ = Result a m wr (suc δ) second
  module Law = Five (a + m)

  error-line-up : (wr + 2 * δ) + 2 ≡ wr + 2 * suc δ
  error-line-up = solve wr δ
    where
    solve : ∀ x y → (x + 2 * y) + 2 ≡ x + 2 * suc y
    solve = Solver.solve-∀

  intermediate : ∀ j → P.Step.After.probability j ≡ Q′.Step.Before.probability j
  intermediate j = Law.probability-weight-cong (suc a) (suc a) (weights-line-up wr δ enough) error-line-up
    P.Step.A≤n P.Step.B′≤n P.Step.A≤n P.Step.B′≤n P.Step.hW
    Q′.Step.A≤n Q′.Step.hB Q′.Step.A≤n Q′.Step.hB Q′.Step.W≤n j

  decreasing-two : ∀ (i j k : Fin (suc (a + m))) → Q′.Step.After.probability k Q.< P.Step.Before.probability i
  decreasing-two i j k = QP.<-trans (Q′.decreasing j k)
    (subst (λ p → p Q.< P.Step.Before.probability i) (intermediate j) (P.decreasing i j))

-- A nonempty path records each checked step and the weight condition
-- needed to identify the next step's input with the previous output.
module Paths (a m wr : ℕ) (i : Fin (suc (a + m))) where
  Cert : ℕ → Set
  Cert δ = T (conditions (suc a) m (suc wr) δ)

  data Path (δ : ℕ) (first : Cert δ) : ℕ → Set where
    one : Path δ first zero
    next : ∀ {k} (following : Cert (suc δ)) → 3 ≤ suc wr ∸ δ →
      Path (suc δ) following k → Path δ first (suc k)

  start : ∀ {δ} → Cert δ → Q.ℚ
  start {δ} first = Result.Step.Before.probability a m wr δ first i

  finish : ∀ {δ first k} → Path δ first k → Q.ℚ
  finish {δ} {first} one = Result.Step.After.probability a m wr δ first i
  finish (next following enough rest) = finish rest

  adjacent : ∀ {δ} (first : Cert δ) (following : Cert (suc δ)) →
    3 ≤ suc wr ∸ δ → start {suc δ} following Q.< start {δ} first
  adjacent {δ} first following enough = subst (λ p → p Q.< start {δ} first)
    (TwoSteps.intermediate a m wr δ first following enough i)
    (Result.decreasing a m wr δ first i i)


  decreasing-path : ∀ {δ first k} (path : Path δ first k) → finish path Q.< start {δ} first
  decreasing-path {δ} {first} one = Result.decreasing a m wr δ first i i
  decreasing-path {δ} {first} (next {k} following enough rest) = QP.<-trans
    (decreasing-path {δ = suc δ} {first = following} {k = k} rest)
    (adjacent {δ} first following enough)

  -- Build a path from certificates and alignment bounds indexed by offset.
  build : ∀ δ k (certs : ∀ j → j ≤ k → Cert (j + δ)) →
    (∀ j → j Data.Nat.Base.< k → 3 ≤ suc wr ∸ (j + δ)) →
    Path δ (certs zero Data.Nat.Base.z≤n) k
  build δ zero certs enough = one
  build δ (suc k) certs enough = next (certs 1 (s≤s Data.Nat.Base.z≤n))
    (enough zero (s≤s Data.Nat.Base.z≤n))
    (build (suc δ) k (λ j le → subst Cert (sym (N.+-suc j δ)) (certs (suc j) (s≤s le)))
      (λ j lt → subst (λ z → 3 ≤ suc wr ∸ z) (sym (N.+-suc j δ)) (enough (suc j) (s≤s lt))))
