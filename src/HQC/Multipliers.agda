{-# OPTIONS --safe --without-K #-}
-- Multiplier symmetry of cyclic autocorrelation.
--
-- If a permutation μ of ℤ/n sends the shift by s to the shift by d,
-- μ(t + s) = μ(t) + d, then A(s)(x ∘ μ) = A(d)(x) (`transport`). Since
-- x ↦ x ∘ μ permutes the words of each weight, the joint law of (|x|, A(d))
-- over all words equals that of (|x|, A(s)) (`same-law`).
--
-- Multiplication by a unit u of ℤ/n, t ↦ u·t, is such a permutation with
-- s = 1 and d = u (`unit-law`). For prime n every d ≠ 0 is a unit, so all
-- the A(d), d ≠ 0, have the law of A(1) (`HQC.MultipliersPrime`).
open import Data.Nat.Base using (ℕ; suc)
module HQC.Multipliers (predN : ℕ) where

open import Data.Nat.Base using (_+_; _*_; _%_; _≡ᵇ_)
import Data.Nat.Properties as NP
import Data.Nat.DivMod as D
open import Data.Bool.Base using (Bool; _∧_)
open import Data.Fin.Base as F using (Fin; toℕ)
import Data.Fin.Properties as FP
open import Data.Fin.Permutation using (Permutation; permutation; _⟨$⟩ʳ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym)
open import Probability.FixedWeight using (Vector; weight; vectors; count; weight-cong; weight-permute)
open import Probability.WordSums using (count-permute)
import Fourier.CyclicGroup predN as Cyclic
open Cyclic using (_⊕_; wrap; repr; eta)
open import HQC.Runs predN using (n; autocorrelation)

-- A(s)(x ∘ μ) = A(d)(x) when μ(t + s) = μ(t) + d.
transport : ∀ (μ : Permutation n n) s d → (∀ t → μ ⟨$⟩ʳ (t ⊕ s) ≡ (μ ⟨$⟩ʳ t) ⊕ d) →
  ∀ x → autocorrelation s (λ t → x (μ ⟨$⟩ʳ t)) ≡ autocorrelation d x
transport μ s d shift x =
  trans (weight-cong {n} (λ t → cong (λ i → x (μ ⟨$⟩ʳ t) ∧ x i) (shift t)))
        (weight-permute μ (λ t → x t ∧ x (t ⊕ d)))

autocorrelation-cong : ∀ d {x y : Vector n} → (∀ i → x i ≡ y i) → autocorrelation d x ≡ autocorrelation d y
autocorrelation-cong d e = weight-cong {n} (λ t → cong₂ _∧_ (e t) (e (t ⊕ d)))

-- For every q, the number of words x with q(|x|, A(d)) equals the number with
-- q(|x|, A(s)).
same-law : ∀ (μ : Permutation n n) s d → (∀ t → μ ⟨$⟩ʳ (t ⊕ s) ≡ (μ ⟨$⟩ʳ t) ⊕ d) →
  ∀ (q : ℕ → ℕ → Bool) →
  count (λ x → q (weight x) (autocorrelation d x)) (vectors n) ≡ count (λ x → q (weight x) (autocorrelation s x)) (vectors n)
same-law μ s d shift q =
  trans (Probability.FixedWeight.count-cong
          (λ x → cong₂ q (sym (weight-permute μ x)) (sym (transport μ s d shift x))) (vectors n))
        (count-permute μ (λ x → q (weight x) (autocorrelation s x))
          (λ e → cong₂ q (weight-cong {n} e) (autocorrelation-cong s e)))
  where import Probability.FixedWeight

------------------------------------------------------------------------
-- Multiplication by a unit.

-- t ↦ u·t on ℤ/n.
scale : ℕ → Fin n → Fin n
scale u t = wrap (u * toℕ t)

private
  -- (u·a) mod n depends only on a mod n.
  mod-right : ∀ u a → (u * (a % n)) % n ≡ (u * a) % n
  mod-right u a = trans (D.%-distribˡ-* u (a % n) n)
    (trans (cong (λ z → ((u % n) * z) % n) (D.m%n%n≡m%n a n)) (sym (D.%-distribˡ-* u a n)))

  scale-wrap : ∀ u a → scale u (wrap a) ≡ wrap (u * a)
  scale-wrap u a = FP.toℕ-injective (trans (repr (u * toℕ (wrap a)))
    (trans (cong (λ z → (u * z) % n) (repr a)) (trans (mod-right u a) (sym (repr (u * a))))))

-- Multiplication distributes over addition.
scale-⊕ : ∀ u t s → scale u (t ⊕ s) ≡ scale u t ⊕ scale u s
scale-⊕ u t s = trans (scale-wrap u (toℕ t + toℕ s))
  (trans (cong wrap (NP.*-distribˡ-+ u (toℕ t) (toℕ s))) (sym (Cyclic.wrap-add (u * toℕ t) (u * toℕ s))))

-- If v·u ≡ 1 (mod n), multiplying by v undoes multiplying by u.
cancel : ∀ u v → (v * u) % n ≡ 1 % n → ∀ t → scale v (scale u t) ≡ t
cancel u v inverse t = trans (scale-wrap v (u * toℕ t)) (FP.toℕ-injective (trans (repr (v * (u * toℕ t)))
  (trans (cong (_% n) (sym (NP.*-assoc v u (toℕ t))))
  (trans (D.%-distribˡ-* (v * u) (toℕ t) n)
  (trans (cong (λ z → (z * (toℕ t % n)) % n) inverse)
  (trans (sym (D.%-distribˡ-* 1 (toℕ t) n))
  (trans (cong (_% n) (NP.*-identityˡ (toℕ t))) (Cyclic.small t))))))))

-- t ↦ u·t, for a unit u with inverse v.
multiplier : ∀ u v → (v * u) % n ≡ 1 % n → Permutation n n
multiplier u v inverse = permutation (scale u) (scale v) (cancel v u (trans (cong (_% n) (NP.*-comm u v)) inverse)) (cancel u v inverse)

-- For a unit u, the joint law of (|x|, A(u)) is the joint law of (|x|, A(1)).
unit-law : ∀ u v → (v * u) % n ≡ 1 % n → ∀ (q : ℕ → ℕ → Bool) →
  count (λ x → q (weight x) (autocorrelation (wrap u) x)) (vectors n) ≡ count (λ x → q (weight x) (autocorrelation (wrap 1) x)) (vectors n)
unit-law u v inverse = same-law (multiplier u v inverse) (wrap 1) (wrap u)
  (λ t → trans (scale-⊕ u t (wrap 1)) (cong (scale u t ⊕_) (trans (scale-wrap u 1) (cong wrap (NP.*-identityʳ u)))))
