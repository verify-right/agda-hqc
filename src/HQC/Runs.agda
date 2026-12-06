{-# OPTIONS --safe --without-K #-}
-- Cyclic autocorrelation and runs.
--
-- For a word x of length n and a shift d, A(d) = #{t : xₜ = x_{t+d} = 1} is
-- the cyclic autocorrelation of supp x. A run of x is a maximal cyclic
-- interval of ones; for x ≠ 1ⁿ each run has exactly one end t, with xₜ = 1
-- and x_{t+1} = 0. Splitting each one of x by the next coordinate gives
--   |x| = A(d) + E(d),   E(d) = #{t : xₜ = 1, x_{t+d} = 0}   (`split`),
-- so A(1) = |x| − (number of runs).
--
-- In HQC, given the key x, two coordinates i ≠ j of x·r with r uniform of
-- weight ω_r have covariance (K(2|x| − 2A(i − j)) − K(|x|)²)/4, with K the
-- normalized Krawtchouk value (`HQC.ErrorCoordinates.parity-count`). The
-- variance of |x·r| therefore depends on x only through A.
open import Data.Nat.Base using (ℕ; suc)
module HQC.Runs (predN : ℕ) where

open import Data.Nat.Base using (_+_; _∸_; zero)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Fin.Base as F using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym)
import Data.Nat.Properties as NP
open import Probability.FixedWeight using (Vector; weight)
import Fourier.CyclicGroup predN as Cyclic
open Cyclic using (_⊕_; wrap)

n = suc predN

-- A(d) and E(d).
autocorrelation : Fin n → Vector n → ℕ
autocorrelation d x = weight (λ t → x t ∧ x (t ⊕ d))
ends : Fin n → Vector n → ℕ
ends d x = weight (λ t → x t ∧ not (x (t ⊕ d)))

-- Number of runs.
runs : Vector n → ℕ
runs = ends (wrap 1)

private
  -- The weight of a word is the sum of the weights of its parts on and off a mask.
  weight-split : ∀ {m} (x y : Vector m) → weight x ≡ weight (λ t → x t ∧ y t) + weight (λ t → x t ∧ not (y t))
  weight-split {zero} x y = refl
  weight-split {suc m} x y with x F.zero | y F.zero
  ... | false | _ = weight-split (λ t → x (F.suc t)) (λ t → y (F.suc t))
  ... | true | true = cong suc (weight-split (λ t → x (F.suc t)) (λ t → y (F.suc t)))
  ... | true | false = trans (cong suc (weight-split (λ t → x (F.suc t)) (λ t → y (F.suc t))))
                             (sym (NP.+-suc _ _))

-- |x| = A(d) + E(d).
split : ∀ d (x : Vector n) → weight x ≡ autocorrelation d x + ends d x
split d x = weight-split x (λ t → x (t ⊕ d))

-- Endpoints are the ones not paired with another one under the shift.
ends-minus : ∀ d (x : Vector n) → ends d x ≡ weight x ∸ autocorrelation d x
ends-minus d x = sym (trans (cong (_∸ autocorrelation d x) (split d x))
  (NP.m+n∸m≡n (autocorrelation d x) (ends d x)))
