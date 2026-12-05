{-# OPTIONS --safe --without-K #-}
-- Barrett reduction as in `barrett_reduce` (reference v5.1.0 `vector.c`):
-- with B = 2³², μ = ⌊B/n⌋ and q = ⌊x·μ/B⌋, the value r = x − q·n
-- satisfies 0 ≤ r < 2n whenever x < B; one conditional subtraction of n
-- then gives x mod n (`barrett-correct`). P. Barrett, "Implementing the
-- Rivest Shamir and Adleman public key encryption algorithm on a standard
-- digital signal processor", CRYPTO '86, https://doi.org/10.1007/3-540-47721-7_24.
--
-- Hypotheses: μ·n ≤ B < (μ+1)·n (μ is ⌊B/n⌋) and x < B. The C code computes in
-- 64-bit arithmetic; x·μ < 2⁶⁴ holds for x < 2²⁴, so no overflow occurs.
-- `hqc1/3/5` check the hypotheses on μ for the reference constants.
module HQC.Barrett where

open import Relation.Nullary.Decidable using (yes; no)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _∸_; _^_; _/_; _%_; _≤_; _<_; NonZero)
open import Data.Nat.Properties
open import Data.Nat.DivMod using (m/n*n≤m; m≡m%n+[m/n]*n; m%n<n; [m+kn]%n≡m%n; m<n⇒m%n≡m)
open import Data.Nat.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary.Decidable using (toWitness)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)

module _ (B n μ : ℕ) .{{nzB : NonZero B}} .{{nzn : NonZero n}}
         (μ-low : μ * n ≤ B) (μ-high : B < suc μ * n) where

  quotient : ℕ → ℕ
  quotient x = (x * μ) / B

  -- One conditional subtraction (the C code uses a mask).
  subtract : ℕ → ℕ
  subtract r with r <? n
  ... | yes _ = r
  ... | no _ = r ∸ n

  barrett : ℕ → ℕ
  barrett x = subtract (x ∸ quotient x * n)

  below : ∀ x → quotient x * n ≤ x
  below x = *-cancelʳ-≤ (quotient x * n) x B (begin
    quotient x * n * B  ≡⟨ solve 3 (λ q n b → q :* n :* b := q :* b :* n) refl (quotient x) n B ⟩
    quotient x * B * n  ≤⟨ *-monoˡ-≤ n (m/n*n≤m (x * μ) B) ⟩
    x * μ * n           ≡⟨ *-assoc x μ n ⟩
    x * (μ * n)         ≤⟨ *-monoʳ-≤ x μ-low ⟩
    x * B               ∎)
    where open ≤-Reasoning

  -- x·μ < (q+1)·B, from x·μ = (x·μ mod B) + q·B.
  quotient-high : ∀ x → x * μ < suc (quotient x) * B
  quotient-high x = begin-strict
    x * μ                              ≡⟨ m≡m%n+[m/n]*n (x * μ) B ⟩
    (x * μ) % B + quotient x * B       <⟨ +-monoˡ-< (quotient x * B) (m%n<n (x * μ) B) ⟩
    B + quotient x * B                 ∎
    where open ≤-Reasoning

  above : ∀ x → x < B → x < (2 + quotient x) * n
  above x x<B = *-cancelʳ-< B x ((2 + quotient x) * n) (begin-strict
    x * B                              ≤⟨ *-monoʳ-≤ x (<⇒≤ μ-high) ⟩
    x * (suc μ * n)                    ≡⟨ solve 3 (λ x m n → x :* ((con 1 :+ m) :* n) := x :* m :* n :+ x :* n) refl x μ n ⟩
    x * μ * n + x * n                  <⟨ +-mono-<-≤ (*-monoˡ-< n (quotient-high x)) (*-monoˡ-≤ n (<⇒≤ x<B)) ⟩
    suc (quotient x) * B * n + B * n   ≡⟨ solve 3 (λ q b n → (con 1 :+ q) :* b :* n :+ b :* n := (con 2 :+ q) :* n :* b) refl (quotient x) B n ⟩
    (2 + quotient x) * n * B           ∎)
    where open ≤-Reasoning

  -- For r < 2n, one subtraction gives (r + k·n) mod n.
  subtract-mod : ∀ r k → r < 2 * n → subtract r ≡ (r + k * n) % n
  subtract-mod r k r<2n with r <? n
  ... | yes r<n = sym (trans ([m+kn]%n≡m%n r k n) (m<n⇒m%n≡m r<n))
  ... | no r≮n = sym (begin-equality
    (r + k * n) % n                ≡⟨ cong (λ z → (z + k * n) % n) (sym r≡) ⟩
    ((r ∸ n) + n + k * n) % n      ≡⟨ cong (_% n) (+-assoc (r ∸ n) n (k * n)) ⟩
    ((r ∸ n) + suc k * n) % n      ≡⟨ [m+kn]%n≡m%n (r ∸ n) (suc k) n ⟩
    (r ∸ n) % n                    ≡⟨ m<n⇒m%n≡m small ⟩
    r ∸ n                          ∎)
    where
    open ≤-Reasoning
    r≡ : (r ∸ n) + n ≡ r
    r≡ = m∸n+n≡m (≮⇒≥ r≮n)
    small : r ∸ n < n
    small = +-cancelʳ-< n (r ∸ n) n (begin-strict
      (r ∸ n) + n  ≡⟨ r≡ ⟩
      r            <⟨ r<2n ⟩
      2 * n        ≡⟨ cong (n +_) (+-identityʳ n) ⟩
      n + n        ∎)

  barrett-correct : ∀ x → x < B → barrett x ≡ x % n
  barrett-correct x x<B = trans (subtract-mod r q r<2n) (cong (_% n) x≡)
    where
    open ≤-Reasoning
    q = quotient x
    r = x ∸ q * n
    x≡ : r + q * n ≡ x
    x≡ = m∸n+n≡m (below x)
    r<2n : r < 2 * n
    r<2n = +-cancelʳ-< (q * n) r (2 * n) (begin-strict
      r + q * n        ≡⟨ x≡ ⟩
      x                <⟨ above x x<B ⟩
      (2 + q) * n      ≡⟨ *-distribʳ-+ n 2 q ⟩
      2 * n + q * n    ∎)

-- Reference constants: B = 2³², PARAM_N_MU = ⌊2³²/n⌋.
record Constants (n μ : ℕ) : Set where
  field
    low : μ * n ≤ 2 ^ 32
    high : 2 ^ 32 < suc μ * n

hqc1 : Constants 17669 243079
hqc1 = record { low = toWitness {a? = 243079 * 17669 ≤? 2 ^ 32} _ ; high = toWitness {a? = 2 ^ 32 <? 243080 * 17669} _ }
hqc3 : Constants 35851 119800
hqc3 = record { low = toWitness {a? = 119800 * 35851 ≤? 2 ^ 32} _ ; high = toWitness {a? = 2 ^ 32 <? 119801 * 35851} _ }
hqc5 : Constants 57637 74517
hqc5 = record { low = toWitness {a? = 74517 * 57637 ≤? 2 ^ 32} _ ; high = toWitness {a? = 2 ^ 32 <? 74518 * 57637} _ }

-- Executable check: reduction of the largest accepted HQC-1 candidate.
example : barrett (2 ^ 32) 17669 243079 (Constants.low hqc1) (Constants.high hqc1) 16767880 ≡ 16767880 % 17669
example = refl
