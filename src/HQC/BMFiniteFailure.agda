{-# OPTIONS --safe --without-K #-}
-- A finite recurrence forces the executable correction step to retain errors.
module HQC.BMFiniteFailure where

open import HQC.Byte
open import HQC.Field using (Distinct)
open import HQC.PolynomialAction using (Stream)
open import HQC.BMRegisters using (Beyond; pair)
open import HQC.BMNoRoot using (correct-symbol-unchanged)
open import HQC.Evaluator using (checks)
open import HQC.TruncatedSeries using (sample)
import HQC.BMInvariant as BM
import HQC.SyndromeDecoder as S
open import Data.Nat.Base using (ℕ; _+_; _≤_; _<_)
import Data.Nat.Properties as N
open import Data.Vec.Base using (Vec; lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

module Case (t : ℕ) (xs es : Vec Byte (Data.Nat.Base.suc t))
  (distinct : Distinct xs) (nonzero : ∀ i → lookup xs i ≢ 0𝔽)
  (active : ∀ i → lookup es i ≢ 0𝔽)
  (p : Stream) (degree : Beyond (Data.Nat.Base.suc t) p) (norm : p 0 ≡ 1𝔽)
  (rows : ∀ j → t ≤ j → j < t + t → pair p (checks xs es) j ≡ 0𝔽) where

  private
    module I = BM.Finite t (t + t) (checks xs es) p degree norm rows
    sig = S.locator t (sample (checks xs es) 0 (t + t))

  -- A nonzero error at any of the t+1 nodes survives this correction step.
  unchanged : ∀ (z odd : Vec Byte (Data.Nat.Base.suc t)) i v →
    S.correctSymbol sig z odd (lookup xs i) v ≡ v
  unchanged z odd = correct-symbol-unchanged sig z odd xs es distinct nonzero active
    I.locator-normalized (λ j lt → I.locator-recurrence (t + j)
      (N.m≤m+n t j) (N.+-monoʳ-< t lt))
