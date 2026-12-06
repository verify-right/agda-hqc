{-# OPTIONS --safe --without-K #-}
-- Certified redistribution paths for three HQC parameter sets.
module HQC.CoordinateRedistributionParameters where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (T)
open import Relation.Binary.PropositionalEquality using (sym; subst)
open import Probability.Redistribution using (conditions; hqc-128; hqc-192; hqc-256)
import HQC.CoordinateRedistributionChecked as C

-- A uniform alignment bound for all offsets below k.
enough-bound : ∀ wr k j → 3 + k ≤ suc wr → j < k → 3 ≤ suc wr Data.Nat.Base.∸ (j + 0)
enough-bound wr k j room lt = N.m+n≤o⇒m≤o∸n 3
  (N.≤-trans (N.+-monoʳ-≤ 3 (subst (_≤ k) (sym (N.+-identityʳ j)) (N.<⇒≤ lt))) room)

module Level128 (i : Fin 17669) where
  module P = C.Paths 65 17603 74 i

  certificates : ∀ j → j ≤ 8 → P.Cert (j + 0)
  certificates j le = hqc-128 (j + 0)
    (subst (_< 9) (sym (N.+-identityʳ j)) (s≤s le))

  enough : ∀ j → j < 8 → 3 ≤ 75 Data.Nat.Base.∸ (j + 0)
  enough j = enough-bound 74 8 j (N.m≤m+n 11 64)

  abstract
    path : P.Path 0 (certificates 0 z≤n) 8
    path = P.build 0 8 certificates enough

module Level192 (i : Fin 35851) where
  module P = C.Paths 99 35751 113 i
  certificates : ∀ j → j ≤ 13 → P.Cert (j + 0)
  certificates j le = hqc-192 (j + 0)
    (subst (_< 14) (sym (N.+-identityʳ j)) (s≤s le))
  enough : ∀ j → j < 13 → 3 ≤ 114 Data.Nat.Base.∸ (j + 0)
  enough j = enough-bound 113 13 j (N.m≤m+n 16 98)
  abstract
    path : P.Path 0 (certificates 0 z≤n) 13
    path = P.build 0 13 certificates enough

module Level256 (i : Fin 57637) where
  module P = C.Paths 130 57506 148 i
  certificates : ∀ j → j ≤ 17 → P.Cert (j + 0)
  certificates j le = hqc-256 (j + 0)
    (subst (_< 18) (sym (N.+-identityʳ j)) (s≤s le))
  enough : ∀ j → j < 17 → 3 ≤ 149 Data.Nat.Base.∸ (j + 0)
  enough j = enough-bound 148 17 j (N.m≤m+n 20 129)
  abstract
    path : P.Path 0 (certificates 0 z≤n) 17
    path = P.build 0 17 certificates enough
