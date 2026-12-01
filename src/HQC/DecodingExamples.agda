{-# OPTIONS --safe --without-K #-}
module HQC.DecodingExamples where

open import HQC.Byte
import HQC.SyndromeDecoder as S
import HQC.ReedSolomon as RS
import HQC.PolynomialEuclid as E
open import HQC.PolynomialAction using (pack)
open import HQC.PolynomialDivision using (divide)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Vec.Base as V using (Vec; []; _∷_; map; lookup; tabulate)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base as F using (Fin)
import Data.Fin.Properties as FP
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- The two errors in this shortened [5,1] code cancel in the first check.
generator = map byte (114 ∷ 158 ∷ 180 ∷ 24 ∷ [])
message = byte 83 ∷ []
word = RS.encode generator message
received = map byte (121 ∷ 22 ∷ 144 ∷ 233 ∷ 82 ∷ [])
module Tiny = S.Code 2 1

encoded : map number word ≡ 104 ∷ 22 ∷ 144 ∷ 233 ∷ 83 ∷ []
encoded = refl

zero-first : Tiny.syndromes received F.zero ≡ 0𝔽
zero-first = refl

opaque
  unfolding inverse
  two-errors : Tiny.decode received ≡ message
  two-errors = refl

-- X² + 1 = (X + 1)² in characteristic two.
a = 1𝔽 ∷ 0𝔽 ∷ 1𝔽 ∷ []
b = 1𝔽 ∷ 1𝔽 ∷ []
quotient : map number (proj₁ (divide (1𝔽 ∷ []) a)) ≡ 1 ∷ 1 ∷ 0 ∷ []
quotient = refl

opaque
  unfolding inverse
  common-factor : E.gcd (E.extended (pack a) (pack b)) ≡ pack b
  common-factor = refl

open import HQC.BMRegisters using (prefix)
open import HQC.PolynomialAction using (at)
open import HQC.EuclideanKeyEquation using (power-of-X)

checks = tabulate (Tiny.syndromes received)
sample-bytes : map number checks ≡ 0 ∷ 11 ∷ 176 ∷ 78 ∷ []
sample-bytes = refl

-- Euclid stops when the remainder has fewer than three coefficients.
-- Normalize its syndrome cofactor by its constant term.
euclidean-row = E.stopped 2 (pack (power-of-X 4)) (pack checks)
cofactor = proj₂ (E.Short.second euclidean-row)
normalized = map (inverse (at cofactor 0) ⊗_) (prefix 3 (at cofactor))
bm = S.locator 2 (V.toList checks)

opaque
  unfolding inverse
  euclidean-locator : map number normalized ≡ 1 ∷ 16 ∷ 17 ∷ []
  euclidean-locator = refl

  same-locator : normalized ≡ bm
  same-locator = refl
