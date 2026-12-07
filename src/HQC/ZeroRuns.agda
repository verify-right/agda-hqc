{-# OPTIONS --safe --without-K #-}
-- A zero-run word on a prime cycle is constant.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
open import Modular.Base using (modulus)
module HQC.ZeroRuns (k : ℕ) (prime : Prime (modulus k)) where

open import Data.Nat.Base using (zero; _*_; _≡ᵇ_; _<_; _≤_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; false; T; _xor_; _∧_; if_then_else_)
open import Data.Fin.Base as F using (Fin)
import Data.Fin.Properties as FP
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Probability.FixedWeight using (Vector; weight; vectors; count; count-none)
open import Coding.Binary using (xor-zero)
import Fourier.CyclicGroup (suc k) as C
open import HQC.Runs (suc k) using (n; runs; ends)
open import HQC.SecondMoment (suc k) using (changes; changes-ends)
open import HQC.WeightTwoProducts (suc k) using (Periodic; constant; weight-zero; weight-constant)
open import HQC.WeightTwoPrime k prime using (generates)

private
  step = C.wrap 1
  step≢zero : step ≢ F.zero
  step≢zero eq = N.1+n≢0 (trans (sym (C.repr 1)) (cong F.toℕ eq))

-- If no one-run ends, no adjacent bits differ; the unit shift generates
-- the cycle, so every bit equals the first.
zero-runs-constant : ∀ (x : Vector n) → runs x ≡ 0 → ∀ i → x i ≡ x F.zero
zero-runs-constant x no-runs = constant (generates step step≢zero) periodic
  where
  no-changes : changes step x ≡ 0
  no-changes = trans (changes-ends step x) (cong (2 *_) no-runs)
  periodic : Periodic step x
  periodic i = xor-zero (x i) (x (i C.⊕ step))
    (weight-zero (λ j → x j xor x (j C.⊕ step)) no-changes i)

open import HQC.RunCount k using (Shape)

private
  true⇒T : ∀ {b} → b ≡ true → T b
  true⇒T refl = _

  no-middle-constant : ∀ w (x : Vector n) → suc w < n → weight x ≡ suc w → runs x ≡ 0 → ⊥
  no-middle-constant w x small wx rx = bad (x F.zero)
    (trans (sym (weight-constant x (x F.zero) (zero-runs-constant x rx))) wx)
    where
    bad : ∀ b → (if b then n else 0) ≡ suc w → ⊥
    bad false ()
    bad true eq = N.<-irrefl (sym eq) small

-- A nonempty proper fixed-weight class has no zero-run word.
zero-run-class : ∀ w → suc w < n → count (Shape (suc w) 0) (vectors n) ≡ 0
zero-run-class w small = count-none (Shape (suc w) 0) absent (vectors n)
  where
  absent : ∀ x → Shape (suc w) 0 x ≡ false
  absent x with weight x ≡ᵇ suc w in we | runs x ≡ᵇ 0 in re
  ... | false | _ = refl
  ... | true | false = refl
  ... | true | true = ⊥-elim (no-middle-constant w x small
    (N.≡ᵇ⇒≡ (weight x) (suc w) (true⇒T we)) (N.≡ᵇ⇒≡ (runs x) 0 (true⇒T re)))
