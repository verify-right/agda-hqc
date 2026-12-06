{-# OPTIONS --safe --without-K #-}
-- The executable sampler reduces candidates with `_%_`; the reference uses
-- `barrett_reduce`. They agree on every candidate the sampler reads: the
-- candidates are below 2²⁴ (`ImplementationEncoding.numbers-below`), and
-- Barrett reduction with the reference constants computes c mod n for
-- c < 2³² (`Barrett.barrett-correct`, `Barrett.hqc1/3/5`).
-- This module is not used by the executable build: the JavaScript backend
-- evaluates the constant certificates when it loads a module.
module HQC.ImplementationBarrett where

open import Data.Nat.Base using (ℕ; NonZero; _%_; _^_; _<_)
import Data.Nat.Properties as NP
open import Data.List.Relation.Unary.All as All using (All)
open import Relation.Binary.PropositionalEquality using (_≡_; sym)
open import HQC.Implementation using (Bytes; numbers)
open import HQC.ImplementationEncoding using (numbers-below)
open import HQC.Barrett using (barrett; barrett-correct; Constants; hqc1; hqc3; hqc5)

module Level (n μ : ℕ) .{{_ : NonZero n}} (constants : Constants n μ) where
  open Constants constants

  -- Every candidate c read from the stream has c mod n = barrett c.
  candidates : ∀ m (bs : Bytes) → All (λ c → c % n ≡ barrett (2 ^ 32) n μ low high c) (numbers 3 m bs)
  candidates m bs = All.map (λ c<2²⁴ → sym (barrett-correct (2 ^ 32) n μ low high _
                                            (NP.<-≤-trans c<2²⁴ (NP.^-monoʳ-≤ 2 (NP.m≤m+n 24 8)))))
                            (numbers-below 3 m bs)

module HQC1 = Level 17669 243079 hqc1
module HQC3 = Level 35851 119800 hqc3
module HQC5 = Level 57637 74517 hqc5
