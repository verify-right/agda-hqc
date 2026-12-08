{-# OPTIONS --safe --without-K #-}
-- Exact shared-shell joint regional threshold counts.
module HQC.FinalNoiseRegionEvents where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _*_; _≤ᵇ_; _≡ᵇ_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; _∧_; _xor_; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; cong)
open import Probability.FixedWeight using (Vector; weight; common; count; vectors; total; choose)
open import Probability.Colours using (same; every; every-cong; prod; size)
import Probability.PairOverlap as Pair
import Probability.Weights N.+-*-commutativeSemiring as W
import HQC.FinalNoiseProfile as Profile
import HQC.FinalNoiseProfileEnumeration as Enum

module Joint {m n r : ℕ} (col : Fin n → Fin m) (base : Vector n)
  (region : Fin r → Vector n) (merge : Fin r → Fin m → Fin 4)
  (refines : ∀ j i → merge j (col i) ≡ Pair.code (region j i) (base i))
  (threshold : Fin r → ℕ) where

  module E = Enum.Enumeration col

  merged : (Fin m → ℕ) → Fin r → Fin 4 → ℕ
  merged κ j q = W.sum (λ c → if same (merge j c) q then κ c else 0)

  regional-weight : (Fin m → ℕ) → Fin r → ℕ
  regional-weight κ j = (common base (region j) + merged κ j (suc zero)) ∸ merged κ j zero

  event : Vector n → Bool
  event flips = every (λ j → threshold j ≤ᵇ common (λ i → base i xor flips i) (region j))

  outcome : (Fin m → ℕ) → Bool
  outcome κ = every (λ j → threshold j ≤ᵇ regional-weight κ j)

  determined : ∀ κ flips → Probability.Colours.Match col κ flips ≡ true → event flips ≡ outcome κ
  determined κ flips matched = every-cong (λ j → cong (threshold j ≤ᵇ_)
    (Profile.refined-region-weight col (merge j) (region j) base flips κ (refines j) matched))

  -- All terms refer to the same fixed-weight error vector; the colours must
  -- include every coordinate, including any unselected complement.
  exact : ∀ e →
    count (λ flips → (weight flips ≡ᵇ e) ∧ event flips) (vectors n) ≡
    total (λ κ → if (W.sum κ ≡ᵇ e) ∧ outcome κ
      then prod (λ i → choose (size col i) (κ i)) else 0) E.profiles
  exact e = E.exact-shell-sum e event outcome determined

  -- A nonnegative observable of all regional XOR weights is handled by
  -- the same exact profile sum, including products and factorial moments.
  weighted-exact : (g : (Fin r → ℕ) → ℕ) →
    (∀ a b → (∀ j → a j ≡ b j) → g a ≡ g b) → ∀ e →
    total (λ flips → if weight flips ≡ᵇ e then
      g (λ j → common (λ i → base i xor flips i) (region j)) else 0) (vectors n) ≡
    total (λ κ → (if W.sum κ ≡ᵇ e then
      prod (λ i → choose (size col i) (κ i)) else 0) *
      g (regional-weight κ)) E.profiles
  weighted-exact g respects e = E.exact-weighted-shell-sum e
    (λ flips → g (λ j → common (λ i → base i xor flips i) (region j)))
    (λ κ → g (regional-weight κ))
    (λ κ flips matched → respects _ _ (λ j →
      Profile.refined-region-weight col (merge j) (region j) base flips κ (refines j) matched))
