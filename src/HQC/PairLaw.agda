{-# OPTIONS --safe --without-K #-}
-- The joint law of (|x|, ends_d x) for prime n and d ≠ 0. Since
-- ends_d x = |x| − A_d(x) (`Runs.split`), it is a function of the joint
-- law of (|x|, A_d(x)), which does not depend on d ≠ 0 (`prime-law`). Hence
--   #{x : |x| = W, ends_d x = B} = #{x : |x| = W, runs x = B}   (`ends-law`),
-- and by `RunCount.run-count`
--   (b + 1)·#{x : |x| = w + 1, ends_d x = b + 1} = n·C(w, b)·C(r, b)
-- with w + r = n − 2 (`pair-count`). With `HQC.PairReindex.pair-ends`
-- this is the law of the weight 2·ends_d(x) of the two-point column word.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
open import Modular.Base using (modulus)
module HQC.PairLaw (k : ℕ) (prime : Prime (modulus k)) where

open import Data.Nat.Base using (_+_; _*_; _∸_; _≡ᵇ_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; _∧_)
open import Data.Fin.Base as F using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (weight; vectors; count; count-cong; choose)
import Fourier.CyclicGroup (suc k) as Cyclic
open import HQC.Runs (suc k) using (n; autocorrelation; ends; split)
open import HQC.MultipliersPrime k prime using (prime-law)
open import HQC.RunCount k using (Shape; run-count)

private
  ends-minus : ∀ d x → ends d x ≡ weight x ∸ autocorrelation d x
  ends-minus d x = sym (trans (cong (_∸ autocorrelation d x) (split d x)) (NP.m+n∸m≡n (autocorrelation d x) (ends d x)))

  test : ℕ → ℕ → ℕ → ℕ → Bool
  test W B w a = (w ≡ᵇ W) ∧ (w ∸ a ≡ᵇ B)

ends-law : ∀ (d : Fin n) → d ≢ F.zero → ∀ W B →
  count (λ x → (weight x ≡ᵇ W) ∧ (ends d x ≡ᵇ B)) (vectors n) ≡ count (Shape W B) (vectors n)
ends-law d d≢0 W B = trans (count-cong (λ x → cong (λ e → (weight x ≡ᵇ W) ∧ (e ≡ᵇ B)) (ends-minus d x)) (vectors n))
  (trans (prime-law d d≢0 (test W B))
         (count-cong (λ x → cong (λ e → (weight x ≡ᵇ W) ∧ (e ≡ᵇ B)) (sym (ends-minus (Cyclic.wrap 1) x))) (vectors n)))

pair-count : ∀ (d : Fin n) → d ≢ F.zero → ∀ w r b → k ≡ w + r →
  suc b * count (λ x → (weight x ≡ᵇ suc w) ∧ (ends d x ≡ᵇ suc b)) (vectors n) ≡ n * (choose w b * choose r b)
pair-count d d≢0 w r b e = trans (cong (suc b *_) (ends-law d d≢0 (suc w) (suc b))) (run-count w r b e)
