{-# OPTIONS --safe --without-K #-}
-- Exact moments of the weight of the noise z = x₁·r₁ + x₂·r₂ + x₃·r₃ at
-- prime length n, averaged over all keys and multipliers of the given
-- weights. With, for each term k,
--   Nₖ = C(n, aₖ)·C(n, bₖ),           (number of samples)
--   κ₁ₖ = C(n, aₖ)·(C(n, bₖ) − 2H(aₖ)),  (character of one coordinate)
--   κ₂ₖ = Nₖ − 2·Σ_{|x|=aₖ} H(2·runs(x)),  (character of z_i ⊕ z_j, i ≠ j)
-- and N, κ₁, κ₂ the products over k:
--   2·Σ|z|  = n·(N − κ₁)                                  (`noise-first`),
--   4·Σ|z|² = n·(n·(N − 2κ₁) + N + (n − 1)·κ₂)            (`noise-second`).
-- So E|z| = n(1 − κ₁/N)/2 and Var|z| = (n/4)·(1 + (n − 1)κ₂/N − n(κ₁/N)²).
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
open import Modular.Base using (modulus)
module HQC.NoiseMomentsPrime (k : ℕ) (prime : Prime (modulus k)) where

open import Data.Nat.Base as ℕ using (zero)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_; _*_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.Fin.Base as F using (Fin)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; length; map; _++_; cartesianProduct)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (Vector; weight; weight-cong; vectors; total; choose; fixed-weight-count)
open import Probability.WordMoments using (odd-count)
open import Probability.Characters using (χ; χ-cong; first-character; second-character; length-filterᵇ)
import Algebra.Properties.Semiring.Sum ZP.+-*-semiring as ΣZ
import Fourier.CyclicGroup (suc k) as Cyclic
open Cyclic using (_⊕_; neg)
open import HQC.NoiseMoments (suc k) using (n; fixed; pairs; term; noise; word; Sample; term-single; term-pair; pair-total; noise-single; noise-pair)
open import HQC.SecondMoment (suc k) using (translate)
open import HQC.SecondMomentPrime k prime using (run-term; pair-sum; pair-zero)

-- Number of samples and characters of one term.
Nt K1t K2t : ℕ → ℕ → ℤ
Nt a b = + choose n a * + choose n b
K1t a b = + choose n a * (+ choose n b - + 2 * + odd-count n a b)
K2t a b = Nt a b - + 2 * + run-term a b

module _ (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ) where

  N K1 K2 : ℤ
  N = (Nt a₁ b₁ * Nt a₂ b₂) * Nt a₃ b₃
  K1 = (K1t a₁ b₁ * K1t a₂ b₂) * K1t a₃ b₃
  K2 = (K2t a₁ b₁ * K2t a₂ b₂) * K2t a₃ b₃

  private
    samples = noise a₁ b₁ a₂ b₂ a₃ b₃

    length-× : ∀ {A B : Set} (xs : List A) (ys : List B) → length (cartesianProduct xs ys) ≡ length xs ℕ.* length ys
    length-× [] ys = refl
    length-× (x ∷ xs) ys = trans (length-++ (map (x ,_) ys) _) (cong₂ ℕ._+_ (length-map (x ,_) ys) (length-× xs ys))
      where
      length-++ : ∀ {C : Set} (us vs : List C) → length (us ++ vs) ≡ length us ℕ.+ length vs
      length-++ [] vs = refl
      length-++ (u ∷ us) vs = cong suc (length-++ us vs)
      length-map : ∀ {C D : Set} (f : C → D) us → length (map f us) ≡ length us
      length-map f [] = refl
      length-map f (u ∷ us) = cong suc (length-map f us)

    length-pairs : ∀ a b → + length (pairs a b) ≡ Nt a b
    length-pairs a b = trans (cong +_ (trans (length-× (fixed a) (fixed b))
        (cong₂ ℕ._*_ (trans (length-filterᵇ _ (vectors n)) (fixed-weight-count n a)) (trans (length-filterᵇ _ (vectors n)) (fixed-weight-count n b)))))
      (ZP.pos-* (choose n a) (choose n b))

    length-samples : + length samples ≡ N
    length-samples = trans (cong +_ (trans (length-× (cartesianProduct (pairs a₁ b₁) (pairs a₂ b₂)) (pairs a₃ b₃)) (cong (ℕ._* length (pairs a₃ b₃)) (length-× (pairs a₁ b₁) (pairs a₂ b₂)))))
      (trans (ZP.pos-* (length (pairs a₁ b₁) ℕ.* length (pairs a₂ b₂)) _)
        (cong₂ _*_ (trans (ZP.pos-* (length (pairs a₁ b₁)) _) (cong₂ _*_ (length-pairs a₁ b₁) (length-pairs a₂ b₂))) (length-pairs a₃ b₃)))

    single : ∀ i → χ (λ s → word s i) samples ≡ K1
    single i = trans (noise-single a₁ b₁ a₂ b₂ a₃ b₃ i)
      (cong₂ _*_ (cong₂ _*_ (term-single a₁ b₁ i) (term-single a₂ b₂ i)) (term-single a₃ b₃ i))

    -- The pair character as a function of d = j − i.
    F : Fin n → ℤ
    F d = ((Nt a₁ b₁ - + 2 * + pair-total a₁ b₁ d) * (Nt a₂ b₂ - + 2 * + pair-total a₂ b₂ d)) * (Nt a₃ b₃ - + 2 * + pair-total a₃ b₃ d)

    pair : ∀ i j → χ (λ s → word s i xor word s j) samples ≡ F (neg i ⊕ j)
    pair i j = trans (noise-pair a₁ b₁ a₂ b₂ a₃ b₃ i j)
      (cong₂ _*_ (cong₂ _*_ (term-pair a₁ b₁ i j) (term-pair a₂ b₂ i j)) (term-pair a₃ b₃ i j))

    F-zero : F F.zero ≡ N
    F-zero = cong₂ _*_ (cong₂ _*_ (none a₁ b₁) (none a₂ b₂)) (none a₃ b₃)
      where
      none : ∀ a b → Nt a b - + 2 * + pair-total a b F.zero ≡ Nt a b
      none a b = trans (cong (λ t → Nt a b - + 2 * + t) (pair-zero a b)) (ZP.+-identityʳ (Nt a b))

    F-nonzero : ∀ d → d ≢ F.zero → F d ≡ K2
    F-nonzero d d≢0 = cong₂ _*_ (cong₂ _*_ (same a₁ b₁) (same a₂ b₂)) (same a₃ b₃)
      where
      same : ∀ a b → Nt a b - + 2 * + pair-total a b d ≡ K2t a b
      same a b = cong (λ t → Nt a b - + 2 * + t) (pair-sum a b d d≢0)

    sum-constant : ∀ m (c : ℤ) → ΣZ.sum {m} (λ _ → c) ≡ + m * c
    sum-constant zero c = sym (ZP.*-zeroˡ c)
    sum-constant (suc m) c = trans (cong (λ u → c + u) (sum-constant m c)) (sym (step (+ m) c))
      where
      step : ∀ m c → (+ 1 + m) * c ≡ c + m * c
      step = solve-∀

    row : ∀ i → ΣZ.sum {n} (λ j → F (neg i ⊕ j)) ≡ N + + suc k * K2
    row i = trans (sym (ΣZ.sum-permute F (translate i)))
      (cong₂ _+_ F-zero (trans (ΣZ.sum-cong-≗ {suc k} (λ d → F-nonzero (F.suc d) (λ ()))) (sum-constant (suc k) K2)))

  -- 2·Σ|z| = n·(N − κ₁).
  noise-first : + 2 * + total (λ s → weight (word s)) samples ≡ + n * (N - K1)
  noise-first = trans (first-character word samples)
    (trans (ΣZ.sum-cong-≗ {n} (λ i → cong₂ _-_ length-samples (single i))) (sum-constant n (N - K1)))

  -- 4·Σ|z|² = n·(n·(N − 2κ₁) + N + (n − 1)·κ₂).
  noise-second : + 4 * + total (λ s → weight (word s) ℕ.* weight (word s)) samples ≡ + n * (+ n * (N - + 2 * K1) + (N + + suc k * K2))
  noise-second = trans (second-character word samples)
    (trans (ΣZ.sum-cong-≗ {n} (λ i → trans (ΣZ.sum-cong-≗ {n} (λ j → entry i j)) (trans (ΣZ.∑-distrib-+ (λ _ → N - + 2 * K1) (λ j → F (neg i ⊕ j)))
              (cong₂ _+_ (sum-constant n (N - + 2 * K1)) (row i)))))
      (sum-constant n (+ n * (N - + 2 * K1) + (N + + suc k * K2))))
    where
    entry : ∀ i j → + length samples - χ (λ s → word s i) samples - χ (λ s → word s j) samples + χ (λ s → word s i xor word s j) samples
                  ≡ (N - + 2 * K1) + F (neg i ⊕ j)
    entry i j = trans (cong₂ _+_ (cong₂ _-_ (cong₂ _-_ length-samples (single i)) (single j)) (pair i j)) (tidy N K1 (F (neg i ⊕ j)))
      where
      tidy : ∀ N K f → N - K - K + f ≡ (N - + 2 * K) + f
      tidy = solve-∀

------------------------------------------------------------------------
-- The actual HQC noise x₁·r₁ + x₂·r₂ + e, |e| = b₃.
--
-- By `HQC.RotationLaw.noise-rotation`, its sums are those of the case
-- (a₃, b₃) = (1, b₃) divided by n. N, κ₁ still refer to that case, whose
-- sample count N is n times the number of actual samples, so
-- E|z| = n(N − κ₁)/(2N) and E|z|² = n(n(N − 2κ₁) + N + (n − 1)κ₂)/(4N)
-- as before.

open import HQC.RotationLaw (suc k) using (actual; actual-word; noise-rotation)

module _ (a₁ b₁ a₂ b₂ b₃ : ℕ) where
  private
    T₁ T₂ : ℕ
    T₁ = total (λ s → weight (actual-word s)) (actual a₁ b₁ a₂ b₂ b₃)
    T₂ = total (λ s → weight (actual-word s) ℕ.* weight (actual-word s)) (actual a₁ b₁ a₂ b₂ b₃)

    lift : ∀ c T S → + c * + T ≡ S → + n * (+ c * + T) ≡ + c * + (n ℕ.* T)
    lift c T S _ = trans (swap (+ n) (+ c) (+ T)) (cong (+ c *_) (sym (ZP.pos-* n T)))
      where
      swap : ∀ a b t → a * (b * t) ≡ b * (a * t)
      swap = solve-∀

  -- 2·Σ|z| = N − κ₁.
  actual-first : + 2 * + T₁ ≡ N a₁ b₁ a₂ b₂ 1 b₃ - K1 a₁ b₁ a₂ b₂ 1 b₃
  actual-first = ZP.*-cancelˡ-≡ (+ n) _ _
    (trans (lift 2 T₁ _ refl)
      (trans (cong (λ t → + 2 * + t) (sym (noise-rotation a₁ b₁ a₂ b₂ b₃ weight weight-cong)))
        (noise-first a₁ b₁ a₂ b₂ 1 b₃)))

  -- 4·Σ|z|² = n·(N − 2κ₁) + N + (n − 1)·κ₂.
  actual-second : + 4 * + T₂ ≡ + n * (N a₁ b₁ a₂ b₂ 1 b₃ - + 2 * K1 a₁ b₁ a₂ b₂ 1 b₃) + (N a₁ b₁ a₂ b₂ 1 b₃ + + suc k * K2 a₁ b₁ a₂ b₂ 1 b₃)
  actual-second = ZP.*-cancelˡ-≡ (+ n) _ _
    (trans (lift 4 T₂ _ refl)
      (trans (cong (λ t → + 4 * + t) (sym (noise-rotation a₁ b₁ a₂ b₂ b₃ (λ v → weight v ℕ.* weight v) (λ p → cong₂ ℕ._*_ (weight-cong p) (weight-cong p)))))
        (noise-second a₁ b₁ a₂ b₂ 1 b₃)))
