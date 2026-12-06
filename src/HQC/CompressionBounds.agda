{-# OPTIONS --safe --without-K #-}
-- A maximum-over-shell repair of Proposition 6 of ePrint 2025/2259.
-- The mixture law must describe the actual quantization weight. Each
-- conditional risk must use the corresponding conditional noise law.
-- https://eprint.iacr.org/2025/2259
module HQC.CompressionBounds where

open import Data.Nat.Base using (suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; _/_; _≤_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)
import Probability.Rational as P
import HQC.CompressionCounterexamples as C

-- The proposition's counterexample has admissible shells zero and one.
risk : Fin 2 → ℚ
risk zero = C.Proposition6.risk (C.Proposition6.shell 0)
risk (suc zero) = C.Proposition6.risk (C.Proposition6.shell 1)

maximum-risk : P.maximum risk ≡ + 20 / 27
maximum-risk = refl

-- Every distribution on these shells obeys the repaired bound.
mixture-bound : ∀ (mix : P.Distribution 2) → P.E (P.weights mix) risk ≤ + 20 / 27
mixture-bound mix = subst (P.E (P.weights mix) risk ≤_) maximum-risk (P.expectation-maximum mix risk)

open import Data.Rational.Base using (0ℚ)
import Data.Rational.Properties as Q
open import Relation.Nullary.Decidable using (from-yes)

actual-mixture : P.Distribution 2
actual-mixture = record
  { weights = λ { zero → + 1 / 4 ; (suc zero) → + 3 / 4 }
  ; nonneg = λ { zero → from-yes (0ℚ Q.≤? (+ 1 / 4))
                ; (suc zero) → from-yes (0ℚ Q.≤? (+ 3 / 4)) }
  ; normalized = refl }

actual-law : C.Proposition6.risk C.Proposition6.domain ≡ P.E (P.weights actual-mixture) risk
actual-law = refl

actual-bound : C.Proposition6.risk C.Proposition6.domain ≤ + 20 / 27
actual-bound = subst (_≤ + 20 / 27) (sym actual-law) (mixture-bound actual-mixture)
