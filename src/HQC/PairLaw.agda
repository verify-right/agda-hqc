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

open import Data.Nat.Base using (zero; _+_; _*_; _∸_; _≡ᵇ_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Fin.Base as F using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Probability.FixedWeight using (Vector; weight; vectors; count; count-cong; choose; total; upto)
open import Probability.WordMoments using (by-value)
import Fourier.CyclicGroup (suc k) as Cyclic
open import HQC.Runs (suc k) using (n; autocorrelation; ends; split; ends-minus)
open import HQC.MultipliersPrime k prime using (unit-inverse)
open import HQC.PairUnitLaw k using (ends-unit-law)
open import Data.Product.Base using (_,_)
open import HQC.RunCount k using (Shape; run-count)

ends-law : ∀ (d : Fin n) → d ≢ F.zero → ∀ W B →
  count (λ x → (weight x ≡ᵇ W) ∧ (ends d x ≡ᵇ B)) (vectors n) ≡ count (Shape W B) (vectors n)
ends-law d d≢0 W B with unit-inverse d d≢0
... | v , inverse = subst
  (λ shift → count (λ x → (weight x ≡ᵇ W) ∧ (ends shift x ≡ᵇ B)) (vectors n) ≡ count (Shape W B) (vectors n))
  (Cyclic.eta d) (ends-unit-law (F.toℕ d) v inverse W B)

pair-count : ∀ (d : Fin n) → d ≢ F.zero → ∀ w r b → k ≡ w + r →
  suc b * count (λ x → (weight x ≡ᵇ suc w) ∧ (ends d x ≡ᵇ suc b)) (vectors n) ≡ n * (choose w b * choose r b)
pair-count d d≢0 w r b e = trans (cong (suc b *_) (ends-law d d≢0 (suc w) (suc b))) (run-count w r b e)

-- Any statistic G of ends_d, summed over the weight-W words, is a sum over
-- run counts: Σ_{|x| = W} G(ends_d x) = Σ_{B ≤ n} G(B)·#{x : |x| = W, runs x = B}
-- (`ends-sum`). With G(B) = K_k(2B; n) this is the two-coordinate kernel
-- of M-A2 (for ℤ-valued G, apply it to the positive and negative parts).
private
  weight≤ : ∀ {m} (x : Vector m) → weight x ≤ m
  weight≤ {zero} x = z≤n
  weight≤ {suc m} x with x F.zero
  ... | true = s≤s (weight≤ (λ i → x (F.suc i)))
  ... | false = NP.m≤n⇒m≤1+n (weight≤ (λ i → x (F.suc i)))

  ends≤ : ∀ d x → ends d x ≤ n
  ends≤ d x = NP.≤-trans (NP.m≤n+m (ends d x) (autocorrelation d x)) (NP.≤-trans (NP.≤-reflexive (sym (split d x))) (weight≤ x))

ends-sum : ∀ (d : Fin n) → d ≢ F.zero → ∀ W (G : ℕ → ℕ) →
  total (λ x → if weight x ≡ᵇ W then G (ends d x) else 0) (vectors n)
    ≡ upto (λ B → G B * count (Shape W B) (vectors n)) n
ends-sum d d≢0 W G = trans (by-value (ends d) n (ends≤ d) (λ x → weight x ≡ᵇ W) G (vectors n))
  (upto-cong′ n (λ B → cong (G B *_) (ends-law d d≢0 W B)))
  where
  upto-cong′ : ∀ b {g h : ℕ → ℕ} → (∀ j → g j ≡ h j) → upto g b ≡ upto h b
  upto-cong′ zero e = e 0
  upto-cong′ (suc b) e = cong₂ _+_ (upto-cong′ b e) (e (suc b))
