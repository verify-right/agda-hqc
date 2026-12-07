{-# OPTIONS --safe --without-K #-}
-- Normalization of finite weighted event counts.
module HQC.AutocorrelationProbability where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.List.Base using (List)
import Data.Nat.Base
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
import Probability.FixedWeight as FW
import Probability.Games as G

-- A Boolean shell weight restricts a finite event count to the shell.
weighted-count : ∀ {A : Set} (event shell : A → Bool) (xs : List A) →
  G.Pr (λ x → if shell x then 1 else 0) xs event ≡
  FW.count (λ x → event x ∧ shell x) xs
weighted-count event shell xs = trans (FW.total-cong point xs)
  (sym (FW.count-total (λ x → event x ∧ shell x) xs))
  where
  point : ∀ x → (if shell x then 1 else 0) Data.Nat.Base.* G.[ event x ] ≡
    (if event x ∧ shell x then 1 else 0)
  point x with event x | shell x
  ... | true | true = refl
  ... | true | false = refl
  ... | false | true = refl
  ... | false | false = refl

open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Nat.Combinatorics using (_C_)
open import Data.Rational.Base as Q using (NonZero; _*_)
open import Relation.Binary.PropositionalEquality using (cong)
import Probability.ConditionalWord as CW
import Probability.Rational as R
open import Probability.Conditional using (given)

module Shell (n w : ℕ) (event : FW.Vector n → Bool) where
  module Sample = CW.Sample n
  shell : FW.Vector n → Bool
  shell v = FW.weight v ≡ᵇ w
  law-weights = Sample.weights
  law-event = λ i → event (Sample.word i)
  law-shell = λ i → shell (Sample.word i)

  -- A nonzero conditioning mass is required by the conditional-law API.
  normalized-count : .{{nz : NonZero (R.Pr law-weights law-shell)}} →
    given law-weights law-event law-shell Q.* R.ofℕ (n C w) ≡
    R.ofℕ (G.Pr (λ v → if shell v then 1 else 0) (FW.vectors n) event)
  normalized-count {{nz}} = trans
    (cong (given law-weights law-event law-shell Q.*_)
      (cong R.ofℕ (sym (trans (FW.fixed-weight-count n w) (FW.choose≡C n w)))))
    (trans (Sample.count-law event shell {{nz}})
      (cong R.ofℕ (sym (weighted-count event shell (FW.vectors n)))))

open import Data.Nat.Base using (suc)
open import Data.Nat.Primality using (Prime)
open import Modular.Base using (modulus)
import HQC.AutocorrelationTail as A

module Cycle (k : ℕ) (prime : Prime (modulus k)) (w threshold : ℕ) where
  module Tail = A k prime
  module Union = Tail.ShiftUnion w threshold
  event = Union.any-of (Union.events Union.nonzero-shifts)
  module L = Shell (suc (suc k)) w event

  -- Exact normalization for the weight-w word law and the all-shift event.
  normalization : .{{nz : NonZero (R.Pr L.law-weights L.law-shell)}} →
    given L.law-weights L.law-event L.law-shell Q.* R.ofℕ (suc (suc k) C w) ≡
    R.ofℕ (Union.Pr event)
  normalization {{nz}} = L.normalized-count {{nz}}

open import Data.Nat.Base using (_+_; _<_)
open import Data.Rational.Base using (ℚ)

module Division (k : ℕ) (prime : Prime (modulus k)) (w r threshold : ℕ)
                (split : k ≡ w + r) (proper : suc w < suc (suc k)) where
  module P = Cycle k prime (suc w) threshold
  module Tail = A k prime
  module D = Tail.DivisionFree w r threshold split proper

  opaque
    probability : .{{nz : NonZero (R.Pr P.L.law-weights P.L.law-shell)}} → ℚ
    probability {{nz}} = given P.L.law-weights P.L.law-event P.L.law-shell {{nz}}

    probability-def : .{{nz : NonZero (R.Pr P.L.law-weights P.L.law-shell)}} →
      probability {{nz}} ≡ given P.L.law-weights P.L.law-event P.L.law-shell {{nz}}
    probability-def {{nz}} = refl

  count-law : .{{nz : NonZero (R.Pr P.L.law-weights P.L.law-shell)}} →
    probability {{nz}} Q.* R.ofℕ (suc (suc k) C suc w) ≡ R.ofℕ D.all-shifts-count
  count-law {{nz}} = trans (cong (Q._* R.ofℕ (suc (suc k) C suc w)) (probability-def {{nz}}))
    (trans (P.normalization {{nz}}) (cong R.ofℕ (sym D.all-shifts-count-def)))
