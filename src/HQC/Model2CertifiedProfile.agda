{-# OPTIONS --safe --without-K #-}
-- Tie-aware local certificates feed the fixed-profile pivot product.
module HQC.Model2CertifiedProfile where

open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _∸_; _≤_; _<_)
open import Data.Bool.Base using (Bool; not; _∧_)
open import Data.Fin.Base using (Fin)
open import Data.List.Membership.Propositional using (_∈_)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_)
open import Probability.FixedWeight using (count; total)
import Probability.Finite as F
open import HQC.Byte using (Byte)
import HQC.Model2RMProfile as Profile
import HQC.Model2RMLower as Lower
import HQC.ReedMullerShellHistogram as Histogram

module Selected {A : Set} (FA : F.Finite (P.setoid A)) (k : ℕ)
  (q : Fin k → A → Bool) (r shell : ℕ) (below : shell < 64 * r) (sent : Byte) where
  module R = Profile.Selected FA k q r shell below sent
  module L = Lower.Bound r shell below sent

  module Certified {t : ℕ} (excluded : R.C.Ctx → R.Error → Bool) where
    module B = R.Barycentric {t} excluded

    bound : ∀ ρ L′ (block-lower : Fin k → ℕ) →
      (∀ i → block-lower i ≤ count (q i) (F.Finite.elements FA)) →
      L′ * (suc ρ * suc (suc ρ)) ≤
        (2 * suc ρ * L.T.Events.S + L.T.Events.S) ∸ L.T.Events.Q →
      (∀ c → c ∈ R.C.selected → B.Data c) →
      F.product FA block-lower * (L′ ∸ Histogram.balanced r shell (32 * r)) ≤
      total (λ c → count (λ x → not (excluded c x) ∧ R.W.wrong x) R.W.errors) R.C.selected
    bound ρ L′ block-lower blocks cert data-for = B.barycentric-bound L′ block-lower blocks
      (L.certified-lower ρ L′ cert) data-for

    interval-bound : ∀ ρ L′ Slo Qhi (block-lower : Fin k → ℕ) →
      (∀ i → block-lower i ≤ count (q i) (F.Finite.elements FA)) →
      Slo ≤ L.T.Events.S → L.T.Events.Q ≤ Qhi →
      L.T.check-lower ρ L′ Slo Qhi ≡ Data.Bool.Base.true →
      (∀ c → c ∈ R.C.selected → B.Data c) →
      F.product FA block-lower * (L′ ∸ Histogram.balanced r shell (32 * r)) ≤
      total (λ c → count (λ x → not (excluded c x) ∧ R.W.wrong x) R.W.errors) R.C.selected
    interval-bound ρ L′ Slo Qhi block-lower blocks s-bound q-bound checked data-for =
      B.barycentric-bound L′ block-lower blocks (L.check-lower-sound ρ L′ Slo Qhi s-bound q-bound checked) data-for
