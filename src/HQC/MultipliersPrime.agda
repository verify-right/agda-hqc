{-# OPTIONS --safe --without-K #-}
-- For prime n = k + 2, every shift d ≠ 0 is a unit of ℤ/n, so A(d) has the
-- joint law with |x| of A(1) (`prime-law`). With HQC's prime lengths, the
-- n − 1 off-diagonal covariances of |x·r| given x therefore all have the
-- same average over x.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
open import Modular.Base using (modulus)
module HQC.MultipliersPrime (k : ℕ) (prime : Prime (modulus k)) where

open import Data.Nat.Base using (_*_; _%_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool)
open import Data.Fin.Base as F using (Fin; toℕ)
import Data.Fin.Properties as FP
open import Data.Product.Base using (Σ; _,_)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; trans; sym; subst)
open import Probability.FixedWeight using (weight; vectors; count)
import Prime.Field k prime as Field
import Fourier.CyclicGroup (suc k) as Cyclic
open import HQC.Runs (suc k) using (n; autocorrelation)
open import HQC.Multipliers (suc k) using (unit-law)

private
  nonzero : ∀ (d : Fin n) → d ≢ F.zero → ¬ (toℕ d % n ≡ 0 % n)
  nonzero d d≢0 e = d≢0 (FP.toℕ-injective (trans (sym (Cyclic.small d)) e))

-- Every nonzero shift has an explicitly computable modular inverse.
unit-inverse : ∀ (d : Fin n) → d ≢ F.zero → Σ ℕ (λ v → (v * toℕ d) % n ≡ 1 % n)
unit-inverse d d≢0 with Field.nonzero-inverse (toℕ d) (nonzero d d≢0)
... | v , inverse = v , trans (cong (_% n) (NP.*-comm v (toℕ d))) inverse

prime-law : ∀ (d : Fin n) → d ≢ F.zero → ∀ (q : ℕ → ℕ → Bool) →
  count (λ x → q (weight x) (autocorrelation d x)) (vectors n) ≡ count (λ x → q (weight x) (autocorrelation (Cyclic.wrap 1) x)) (vectors n)
prime-law d d≢0 q with unit-inverse d d≢0
... | v , inverse =
  subst (λ e → count (λ x → q (weight x) (autocorrelation e x)) (vectors n) ≡ _) (Cyclic.eta d)
        (unit-law (toℕ d) v inverse q)
