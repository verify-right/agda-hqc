{-# OPTIONS --safe --without-K #-}
-- Product-denominator form of the interpolated recurrence.
module HQC.BMBarycentricExplicit where

open import HQC.Byte
open import HQC.Field using (ring; Distinct)
import HQC.BMBarycentric as B
import HQC.ReedSolomon
import HQC.BMBarycentricProduct as Product
open import Algebra.FiniteSums ring using (sum; sum-cong)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Vec.Base using (Vec; lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; sym; trans; cong; cong₂)

module Construction {t : ℕ} (xs es : Vec Byte (suc t)) (distinct : Distinct xs)
  (nonzero : ∀ i → lookup xs i ≢ 0𝔽) (active : ∀ i → lookup es i ≢ 0𝔽) where
  module C = B.Construction xs es distinct nonzero active
  module E = Product.Exact xs distinct

  -- R(βᵢ) = 1/dᵢ · 1/(eᵢ βᵢ), with dᵢ the product of gaps.
  value : ∀ i → HQC.ReedSolomon.eval C.Rpoly (lookup xs i) ≡
    inverse (E.denominator i) ⊗ inverse (lookup es i ⊗ lookup xs i)
  value i = trans (C.value i) (cong (_⊗ inverse (lookup es i ⊗ lookup xs i))
    (Product.At.weight-is-inverse xs distinct i))

  -- D is the sum of 1/dᵢ² · 1/(eᵢ βᵢ).
  leading : C.D ≡ sum (suc t) (λ i →
    (inverse (E.denominator i) ⊗ inverse (lookup es i ⊗ lookup xs i)) ⊗ inverse (E.denominator i))
  leading = trans (sym C.leading) (sum-cong (suc t) _ _ (λ i →
    cong₂ _⊗_ (cong (_⊗ inverse (lookup es i ⊗ lookup xs i))
      (Product.At.weight-is-inverse xs distinct i)) (Product.At.weight-is-inverse xs distinct i)))
