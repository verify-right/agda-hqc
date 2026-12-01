{-# OPTIONS --safe --cubical-compatible #-}
module HQC.Byte where

open import Data.Bool.Base using (Bool; true; false; _xor_)
import Data.Bool.Properties as B
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; zipWith; replicate)
open import Data.Fin.Base as F using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)

Bits = Vec Bool
Byte = Bits 8

infixl 6 _⊕_
_⊕_ : ∀ {n} → Bits n → Bits n → Bits n
_⊕_ = zipWith _xor_

zeros : ∀ n → Bits n
zeros n = replicate n false

basis : ∀ {n} → Fin n → Bits n
basis F.zero    = true ∷ zeros _
basis (F.suc i) = false ∷ basis i

0𝔽 1𝔽 α : Byte
0𝔽 = zeros 8
1𝔽 = basis F.zero
α = true ∷ true ∷ zeros 6

-- Multiplication by X, reducing X⁸ to 1 + X + X³ + X⁴ (0x11B).
xtime : Byte → Byte
xtime (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []) =
  h ∷ (a xor h) ∷ b ∷ (c xor h) ∷ (d xor h) ∷ e ∷ f ∷ g ∷ []

scale : Bool → Byte → Byte
scale false a = 0𝔽
scale true  a = a

product : ∀ {n} → Bits n → Byte → Byte
product [] a = 0𝔽
product (b ∷ bs) a = scale b a ⊕ product bs (xtime a)

infixl 7 _⊗_
_⊗_ : Byte → Byte → Byte
_⊗_ = product

-- Tests and RS constants use normal polynomial-basis byte values.
open import Data.Nat.DivMod using (_/_; _%_)
open import Data.Nat.Base using (_≡ᵇ_; _+_)

lowBits : ∀ n → ℕ → Bits n
lowBits zero    a = []
lowBits (suc n) a = ((a % 2) ≡ᵇ 1) ∷ lowBits n (a / 2)

byte : ℕ → Byte
byte = lowBits 8

number : ∀ {n} → Bits n → ℕ
number [] = 0
number (false ∷ bs) = let k = number bs in k + k
number (true  ∷ bs) = let k = number bs in suc (k + k)

infix 4 _≟_
open import Data.Vec.Properties using (≡-dec)
open import Relation.Nullary.Decidable using (Dec)
_≟_ : (a b : Byte) → Dec (a ≡ b)
_≟_ = ≡-dec B._≟_

isZero : ∀ {n} → Bits n → Bool
isZero [] = true
isZero (false ∷ bs) = isZero bs
isZero (true ∷ bs) = false

square : Byte → Byte
square x = x ⊗ x

-- Seven iterations give exponent 127, and squaring gives 254.
opaque
  inverse : Byte → Byte
  inverse a = square (onesPower 7)
    where
    onesPower : ℕ → Byte
    onesPower zero = 1𝔽
    onesPower (suc n) = a ⊗ square (onesPower n)

  inverse-one : inverse 1𝔽 ≡ 1𝔽
  inverse-one = refl
