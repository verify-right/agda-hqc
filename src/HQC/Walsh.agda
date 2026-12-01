{-# OPTIONS --safe --without-K #-}
module HQC.Walsh where

open import HQC.ReedMuller
open import Data.Bool.Base using (false; true)
open import Data.Integer.Base using (ℤ; +_; _-_)
import Data.Integer.Properties as Z
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong₂; sym)

-- Positive signed score chooses constant one. Natural counts keep the
-- nearest-codeword proof in the Hamming metric.
signed : Costs → ℤ
signed (a , b) = (+ a) - (+ b)

-- The radix-2 butterfly with twiddle factor z.
forward : ℤ → ℤ × ℤ → ℤ × ℤ
forward z (a , b) = (a Data.Integer.Base.+ z Data.Integer.Base.* b , a - z Data.Integer.Base.* b)

private
  plusLaw : ∀ a b c d → ((a Data.Integer.Base.+ c) - (b Data.Integer.Base.+ d)) ≡
                         ((a - b) Data.Integer.Base.+ (c - d))
  plusLaw = solve 4 (λ a b c d → (a :+ c) :- (b :+ d) := (a :- b) :+ (c :- d)) refl

  minusLaw : ∀ a b c d → ((a Data.Integer.Base.+ d) - (b Data.Integer.Base.+ c)) ≡ ((a - b) - (c - d))
  minusLaw = solve 4 (λ a b c d → (a :+ d) :- (b :+ c) := (a :- b) :- (c :- d)) refl

walsh-butterfly : ∀ a b →
  (signed (combine false a b) , signed (combine true a b)) ≡ forward (+ 1) (signed a , signed b)
walsh-butterfly (a , b) (c , d) rewrite Z.*-identityˡ (signed (c , d)) =
  cong₂ _,_ (plusLaw (+ a) (+ b) (+ c) (+ d)) (minusLaw (+ a) (+ b) (+ c) (+ d))
