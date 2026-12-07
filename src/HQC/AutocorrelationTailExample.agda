{-# OPTIONS --safe --without-K #-}
module HQC.AutocorrelationTailExample where

open import Data.Nat.Base using (_≤ᵇ_; _≡ᵇ_)
open import Data.Nat.Primality using (prime?)
open import Data.Fin.Base as F using (zero; suc)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Probability.FixedWeight using (weight; vectors; total)
open import HQC.Runs 6 using (autocorrelation)
open import HQC.AutocorrelationTail 5 (from-yes (prime? 7))

-- Seven weight-three words have autocorrelation at least two at shift one.
example : total (λ x → if weight x ≡ᵇ 3 then
  (if 2 ≤ᵇ autocorrelation (suc zero) x then 1 else 0) else 0) (vectors 7) ≡ 7
example = trans (tail-by-runs (suc zero) (λ ()) 3 2) refl

open import Data.Nat.Base using (_≤_)
open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open ShiftUnion 3 2

-- A union over shifts one and two is bounded by two single-shift tails.
union-example : Pr (any-of (events (suc zero ∷ suc (suc zero) ∷ []))) ≤ 14
union-example = union-tail (suc zero ∷ suc (suc zero) ∷ []) ((λ ()) ∷ (λ ()) ∷ [])

-- All six nonzero shifts are covered, without assuming independent events.
all-shifts-example : Pr (any-of (events nonzero-shifts)) ≤ 42
all-shifts-example = all-shifts-tail

open import Data.Bool.Base using (_∨_; true)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary.Decidable using (does)
open import Probability.FixedWeight using (Vector)

three-consecutive : Vector 7
three-consecutive i = does (i ≟ zero) ∨ does (i ≟ suc zero) ∨ does (i ≟ suc (suc zero))

witness-example : any-of (events nonzero-shifts) three-consecutive ≡ true
witness-example = high-correlation-in-union (suc zero) three-consecutive (λ ()) refl

open import Probability.FixedWeight using (count)
open import HQC.RunCount 5 using (Shape)

-- The exact class has 21 words; its division-free upper bound is 42.
run-class-example : count (Shape 3 2) (vectors 7) ≤ 42
run-class-example = run-class-upper 2 3 1 refl

open import Data.Nat.Base using (s≤s; z≤n)
open import HQC.ZeroRuns 5 (from-yes (prime? 7)) using (zero-run-class)

-- A proper nonempty weight class has no zero-run word.
zero-run-example : count (Shape 3 0) (vectors 7) ≡ 0
zero-run-example = zero-run-class 2 (s≤s (s≤s (s≤s (s≤s z≤n))))

module DivisionExample = DivisionFree 2 3 2 refl (s≤s (s≤s (s≤s (s≤s z≤n))))

-- The division-free bound includes all six nonzero shifts.
division-free-example : Pr (any-of (events nonzero-shifts)) ≤ 42
division-free-example = DivisionExample.all-shifts-upper

fast-tail-example : DivisionExample.fast-tail ≡ 7
fast-tail-example = refl

truncated-tail-example : DivisionExample.fast-tail ≡ 7
truncated-tail-example = Relation.Binary.PropositionalEquality.trans
  (DivisionExample.fast-tail-truncate 1 6 refl refl) refl

truncated-union-example : Pr (any-of (events nonzero-shifts)) ≤ 42
truncated-union-example = DivisionExample.all-shifts-truncated 1 6 refl refl
