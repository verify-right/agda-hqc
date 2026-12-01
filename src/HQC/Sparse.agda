{-# OPTIONS --safe --without-K #-}
open import Data.Nat.Base using (ℕ; suc)
module HQC.Sparse (predN : ℕ) where

open import Coding.Binary
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; cong₂; trans; sym)
import Coding.CommutingShifts R as Shifts
import Fourier.CyclicGroup predN as Cyclic
import Algebra.FiniteSums R as S
module Shift = Shifts.GroupAction Cyclic.cyclic
n = suc predN
Positions = List (Fin n)

-- Expansion uses parity of occurrences. Fixed-weight samples have distinct
-- positions, but the multiplication law does not need that assumption.
expand : Positions → Word n
expand [] = zero
expand (t ∷ ts) = delta t ⊞ expand ts

multiply : Positions → Word n → Word n
multiply [] f i = false
multiply (t ∷ ts) f i = f (Shift.shift t i) xor multiply ts f i

sparse-product : ∀ ts f → multiply ts f ≐ Shift.F.act (expand ts) f
sparse-product [] f i = sym (trans (S.sum-cong n _ _ (λ t → Law.zeroˡ (f (Shift.shift t i)))) (S.sum-zero n))
sparse-product (t ∷ ts) f i =
  let shifted = λ j → f (Shift.shift j i)
      u = λ j → delta t j ∧ shifted j
      v = λ j → expand ts j ∧ shifted j
  in trans (cong₂ _xor_ (sym (S.select n t shifted)) (sparse-product ts f i))
     (trans (sym (S.sum-add n u v))
       (S.sum-cong n _ _ (λ j → sym (Law.distribʳ (shifted j) (delta t j) (expand ts j)))))


-- Use natural register indices when the input is a packed array. For
-- canonical offsets this is exactly the Fin-indexed cyclic rotation.
import Data.Nat.Base as N
open import Data.Nat.DivMod using (_%_)
import Data.Fin.Base as F
import Data.List.Base as List

multiplyAt : List ℕ → (ℕ → Bool) → ℕ → Bool
multiplyAt [] f i = false
multiplyAt (t ∷ ts) f i = f (((n N.∸ t) N.+ i) % n) xor multiplyAt ts f i

indexed-product : ∀ ts f i →
  multiplyAt (List.map F.toℕ ts) f (F.toℕ i) ≡ multiply ts (λ j → f (F.toℕ j)) i
indexed-product [] f i = E.refl
indexed-product (t ∷ ts) f i = cong₂ _xor_ (E.cong f (sym
  (trans (E.cong F.toℕ (Cyclic.left-wrap (n N.∸ F.toℕ t) i)) (Cyclic.repr ((n N.∸ F.toℕ t) N.+ F.toℕ i)))))
  (indexed-product ts f i)
