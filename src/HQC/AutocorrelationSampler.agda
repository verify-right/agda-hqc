{-# OPTIONS --safe --without-K #-}
-- Transfer a two-key autocorrelation event through finite key sampling.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
open import Modular.Base using (modulus)
module HQC.AutocorrelationSampler (k : ℕ) (prime : Prime (modulus k)) where

open import Data.Nat.Base using (_*_; _^_; _≤_)
open import Data.Bool.Base using (Bool; _∧_; _∨_)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≗_; refl; cong; cong₂)
open import Probability.FixedWeight using (Vector; weight-cong)
import Probability.WordSums as WS
open import Probability.RejectionSampling using (ind)
import HQC.KeygenSampler as KS
import Fourier.CyclicGroup (suc k) as Cyclic
open import HQC.Runs (suc k) using (n; autocorrelation)
open import HQC.AutocorrelationTail k prime using (module ShiftUnion)

module Event (w threshold : ℕ) where
  module U = ShiftUnion w threshold
  bad : Vector n → Bool
  bad = U.any-of (U.events U.nonzero-shifts)

  private
    autocorrelation-cong : ∀ d {x y : Vector n} → x ≗ y → autocorrelation d x ≡ autocorrelation d y
    autocorrelation-cong d eq = weight-cong (λ i → cong₂ _∧_ (eq i) (eq (Cyclic._⊕_ i d)))

    event-cong : ∀ d {x y : Vector n} → x ≗ y → U.event d x ≡ U.event d y
    event-cong d eq = cong (threshold Data.Nat.Base.≤ᵇ_) (autocorrelation-cong d eq)

    union-cong : ∀ ds {x y : Vector n} → x ≗ y → U.any-of (U.events ds) x ≡ U.any-of (U.events ds) y
    union-cong [] eq = refl
    union-cong (d ∷ ds) eq = cong₂ _∨_ (event-cong d eq) (union-cong ds eq)

  bad-cong : ∀ {x y : Vector n} → x ≗ y → bad x ≡ bad y
  bad-cong = union-cong U.nonzero-shifts

  bad-pair : Vector n → Vector n → ℕ
  bad-pair y x = ind (bad y ∨ bad x)

  module Sampler (k₀ T R : ℕ) (exact : T ≡ k₀ * n) where
    module C = KS.Candidates n k₀ T R exact

    private
      ext : C.L.Extensional₂ bad-pair
      ext = (λ x {y} {y′} eq → cong (λ z → ind (z ∨ bad x)) (bad-cong eq)) ,
            (λ y {x} {x′} eq → cong (λ z → ind (bad y ∨ z)) (bad-cong eq))
        where open import Data.Product.Base using (_,_)

    -- Exhausted streams contribute zero; bound their mass separately.
    transfer : ∀ F →
      C.L.pairs w w * C.ΣV F (λ ws → C.L.value bad-pair (C.keygen F w ws)) ≤
      C.N ^ F * WS.sum (λ y → WS.sum (λ x → ind (C.L.ok w w y x) * bad-pair y x))
    transfer F = C.key-transfer F w bad-pair ext
