{-# OPTIONS --safe --without-K #-}
-- SampleFixedWeightVect of the HQC v5.1 specification (Section 3.3) and
-- reference implementation (vect_generate_random_support2, v5.1.0), used
-- for r₁, r₂ and e. It reads w 32-bit words, takes
-- c_i = ⌊word_i·(n − i)/2³²⌋, and runs Floyd's algorithm.
--
-- agda-probability proves, for any word size N:
--   * the array form of the reference code samples as Floyd's algorithm
--     (`Probability.FloydSupport.support-floyd`);
--   * Floyd's algorithm with uniform choices is uniform on w-subsets
--     (`Probability.Floyd.floyd-count`);
--   * the number of word sequences producing a w-subset S lies between
--     Π ⌊N/M⌋·w! and Π (⌊N/M⌋+1)·w!, M = n − w + 1, …, n
--     (`Probability.FloydLemire.sample-lower`, `sample-upper`).
--
-- Here N = 2³². The certificates bound the ratio of the sampler's
-- probability of S to the uniform probability 1/C(n, w),
--   τ_max = Π (⌊N/M⌋+1)·M / N^w   and   τ_min = Π ⌊N/M⌋·M / N^w,
-- for each parameter set (cf. the specification's Table 17). Key generation
-- samples x and y of weight ω with SampleFixedWeightVect$, a rejection
-- sampler, so only the weights ω_r = ω_e need a factor.
module HQC.Sampler where

open import Data.Nat.Base using (ℕ; _*_; _^_; _≤_)
open import Data.Nat.Properties using (_≤?_)
open import Relation.Nullary.Decidable using (Dec; from-yes)
open import Data.Product.Base using (_×_; _,_)
open import Probability.Floyd using (product)
import Probability.FloydLemire as FloydLemire

word : ℕ
word = 2 ^ 32

open FloydLemire word public using (Words; sample; ΣW; τ; σ; sample-upper; sample-lower; words-total)

-- Π M over M = n − w + 1, …, n, the number of choice sequences.
falling : ℕ → ℕ → ℕ
falling = product (λ M → M)

-- 10⁵·Π(⌊N/M⌋+1)·M ≤ a·N^w and b·N^w ≤ 10⁵·Π ⌊N/M⌋·M, i.e.
-- τ_max ≤ a/10⁵ and τ_min ≥ b/10⁵.
Upper Lower : ℕ → ℕ → ℕ → Set
Upper w r a = 100000 * (product τ w r * falling w r) ≤ a * word ^ w
Lower w r b = b * word ^ w ≤ 100000 * (product σ w r * falling w r)

upper? : ∀ w r a → Dec (Upper w r a)
upper? w r a = 100000 * (product τ w r * falling w r) ≤? a * word ^ w

lower? : ∀ w r b → Dec (Lower w r b)
lower? w r b = b * word ^ w ≤? 100000 * (product σ w r * falling w r)

-- HQC-1: n = 17669, ω_r = ω_e = 76.
hqc1-ωr : Upper 76 17593 100016 × Lower 76 17593 99984
hqc1-ωr = from-yes (upper? 76 17593 100016) , from-yes (lower? 76 17593 99984)

-- HQC-3: n = 35851, ω_r = ω_e = 114.
hqc3-ωr : Upper 114 35737 100048 × Lower 114 35737 99952
hqc3-ωr = from-yes (upper? 114 35737 100048) , from-yes (lower? 114 35737 99952)

-- HQC-5: n = 57637, ω_r = ω_e = 150.
hqc5-ωr : Upper 150 57487 100102 × Lower 150 57487 99900
hqc5-ωr = from-yes (upper? 150 57487 100102) , from-yes (lower? 150 57487 99900)
