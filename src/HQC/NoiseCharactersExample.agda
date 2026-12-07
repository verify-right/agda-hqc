{-# OPTIONS --safe --without-K #-}
-- n = 5, keys x = 1 + X, y = 1 + X², decoder coordinates 0 and 1,
-- weights k₁ = k₂ = kₑ = 1. Of the 125 triples, 29 give noise (1, 1) on
-- these coordinates, and the Krawtchouk side of
-- `HQC.NoiseCharacters.noise-law` is 2²·29 = 116. The character at
-- M = (1, 1) is −3. Both values agree with an independent enumeration.
module HQC.NoiseCharactersExample where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary.Decidable using (does)
open import Data.Integer.Base using (+_; -[1+_]; 1ℤ; 0ℤ; _*_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Coding.Binary using (Word; dot; _⊞_)
open import Coding.Krawtchouk using (total; ε)
open import Coding.CosetEnumerator using (null)
open import Coding.SourceCharacters using (kernel)

keep : Fin 2 → Fin 5
keep zero = zero
keep (suc _) = suc zero

open import HQC.NoiseCharacters 4 keep

x y : Word 5
x i = does (i ≟ zero) Data.Bool.Base.∨ does (i ≟ suc zero)
y i = does (i ≟ zero) Data.Bool.Base.∨ does (i ≟ suc (suc zero))

zero₂ ones : Word 2
zero₂ _ = false
ones _ = true

open import HQC.PKE using (module Core)
open Core 4 keep using (noise)

-- Direct enumeration.
direct : triples 1 1 1 (λ r₁ r₂ e → if null ((zero₂ ⊞ noise x y r₁ r₂ e) ⊞ ones) then 1ℤ else 0ℤ) ≡ + 29
direct = refl

-- Krawtchouk side of `noise-law`.
fourier : total 2 (λ u → ε (dot u (zero₂ ⊞ ones)) * (kernel u (X x) 1 * (kernel u (Y y) 1 * (kernel u E 1 * 1ℤ)))) ≡ + 116
fourier = refl

character : triples 1 1 1 (λ r₁ r₂ e → ε (dot ones (zero₂ ⊞ noise x y r₁ r₂ e))) ≡ -[1+ 2 ]
character = refl

-- Key averaging (`averaged-character`), keys of weight 2: the key
-- transform at M = (1, 1) is −10, and the direct sum over all 10·10 key
-- pairs and 125 triples is 100 = (−10)·(−10)·K₁(2; 5).
open import Data.Nat.Base using (_≡ᵇ_)
open import Probability.FixedWeight using (weight)

transform : key-transform X ones 2 1 ≡ -[1+ 9 ]
transform = refl

averaged : total 5 (λ x → if weight x ≡ᵇ 2 then total 5 (λ y → if weight y ≡ᵇ 2 then
  triples 1 1 1 (λ r₁ r₂ e → ε (dot ones (zero₂ ⊞ noise x y r₁ r₂ e))) else 0ℤ) else 0ℤ) ≡ + 100
averaged = refl

-- Joint occurrence of two noise bits. This is the observable form used
-- for simultaneous events, with no product-of-marginals assumption.
joint : Word 2 → Data.Integer.Base.ℤ
joint z = if z zero ∧ z (suc zero) then 1ℤ else 0ℤ

joint-walsh : + 4 * total 2 (λ z → joint z *
  triples 1 1 1 (λ r₁ r₂ e → if null ((zero₂ ⊞ noise x y r₁ r₂ e) ⊞ z) then 1ℤ else 0ℤ))
  ≡ total 2 (λ u → total 2 (λ z → joint z * ε (dot u (zero₂ ⊞ z))) *
      (kernel u (X x) 1 * (kernel u (Y y) 1 * (kernel u E 1 * 1ℤ))))
joint-walsh = noise-observable-walsh x y 1 1 1 zero₂ joint

joint-count : + 4 * total 2 (λ z → joint z *
  triples 1 1 1 (λ r₁ r₂ e → if null ((zero₂ ⊞ noise x y r₁ r₂ e) ⊞ z) then 1ℤ else 0ℤ)) ≡ + 116
joint-count = refl
