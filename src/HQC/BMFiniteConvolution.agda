{-# OPTIONS --safe --without-K #-}
-- Finite convolution identities used by the Berlekamp–Massey invariant.
module HQC.BMFiniteConvolution where

open import HQC.Byte
open import HQC.PolynomialAction using (Stream)
open import HQC.TruncatedSeries using (conv; conv-cong)
open import HQC.TruncatedSeriesCommutation using (conv-commute)
open import HQC.BMRegisters using (pair; Beyond; prefix; realise)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _∸_; z≤n; s≤s)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong; cong₂; refl)

-- Truncating two bounded coefficient streams preserves their action, so
-- their two convolution operators commute on every finite prefix.
pair-commute : ∀ d e (f g y : Stream) → Beyond d f → Beyond e g → ∀ j →
  pair f (pair g y) j ≡ pair g (pair f y) j
pair-commute d e f g y fd gd j =
  trans (sym (realise d f fd (pair g y) j))
    (trans (conv-cong (prefix d f) (λ i → sym (realise e g gd y i)) j)
      (trans (conv-commute (prefix d f) (prefix e g) y j)
        (trans (conv-cong (prefix e g) (λ i → realise d f fd y i) j)
          (realise e g gd (pair f y) j))))

-- A finite convolution coefficient vanishes if each contributing term
-- vanishes. No condition is imposed outside the index interval 0..j.
pair-zero-on : ∀ (f y : Stream) j →
  (∀ i → i ≤ j → f i ⊗ y (j ∸ i) ≡ 0𝔽) → pair f y j ≡ 0𝔽
pair-zero-on f y zero terms = cong (_⊕ 0𝔽) (terms 0 z≤n)
pair-zero-on f y (suc j) terms = cong₂ _⊕_ (terms 0 z≤n)
  (pair-zero-on (λ i → f (suc i)) y j (λ i le → terms (suc i) (s≤s le)))
