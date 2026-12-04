{-# OPTIONS --safe --without-K #-}
-- The second moment of the weight of a cyclic product at prime length,
-- averaged over keys of weight a, in terms of runs.
--
-- For prime n, every d ≠ 0 gives the same sum Σ_{|x|=a} H(c_d(x))
-- (`MultipliersPrime.prime-law`), c_0 = 0, and c_1(x) = 2·runs(x). So
-- `SecondMoment.averaged` becomes
--
--   2·Σ_{|x|=a, |r|=b} |x·r|² + n(n − 1)·Σ_{|x|=a} H(2·runs(x)) = 2n²·H(a)·C(n, a)
--                                                                (`prime-moment`),
-- and, with the run count N(a, B) = n·C(a − 1, B − 1)·C(n − a − 1, B − 1)/B
-- (`RunCount.run-count`), for 1 ≤ a ≤ n − 1,
--
--   Σ_{|x|=a} H(2·runs(x)) = Σ_{B ≥ 1} N(a, B)·H(2B)             (`by-runs`).
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
open import Modular.Base using (modulus)
module HQC.SecondMomentPrime (k : ℕ) (prime : Prime (modulus k)) where

open import Data.Nat.Base using (zero; _+_; _*_; _∸_; _/_; _≡ᵇ_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
import Data.Nat.DivMod as D
open import Data.Bool.Base using (Bool; true; false; _∧_; _xor_; if_then_else_; T)
open import Data.Fin.Base as F using (Fin)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Probability.FixedWeight using (Vector; weight; vectors; count; total; total-cong; weight-cong; choose; upto)
open import Probability.WordMoments using (odd-count; odd-count-zero; same-sums; by-value; sum-constant; weight-zeros)
import Algebra.Properties.Semiring.Sum NP.+-*-semiring as Σ
open Σ using (sum)
import Fourier.CyclicGroup (suc k) as Cyclic
open import HQC.Runs (suc k) using (n; autocorrelation; ends; runs; split)
open import HQC.SecondMoment (suc k) using (changes; changes-autocorrelation; changes-ends; square-sum; averaged)
open import HQC.MultipliersPrime k prime using (prime-law)
open import HQC.RunCount k using (run-count)

private
  gate : Bool → ℕ → ℕ
  gate p v = if p then v else 0

  weight≤ : ∀ {m} (v : Vector m) → weight v ≤ m
  weight≤ v = subst (weight v ≤_) (weight-zeros v) (NP.m≤m+n _ _)

  autocorrelation≤ : ∀ d x → autocorrelation d x ≤ n
  autocorrelation≤ d x = weight≤ (λ t → x t ∧ x (t Cyclic.⊕ d))

  runs≤ : ∀ x → runs x ≤ n
  runs≤ x = weight≤ (λ t → x t ∧ Data.Bool.Base.not (x (t Cyclic.⊕ Cyclic.wrap 1)))
    where import Data.Bool.Base

  is : ∀ {u v} → (u ≡ᵇ v) ≡ true → u ≡ v
  is {u} {v} e = NP.≡ᵇ⇒≡ u v (subst T (sym e) _)

module _ (a b : ℕ) where

  private
    p : Vector n → Bool
    p x = weight x ≡ᵇ a

    -- Σ_{|x|=a} H(c_d(x)).
    Td : Fin n → ℕ
    Td d = total (λ x → gate (p x) (odd-count n (changes d x) b)) (vectors n)

    -- H(c_d(x)) as a function of A_d(x), for |x| = a.
    F′ : ℕ → ℕ
    F′ v = odd-count n (2 * a ∸ 2 * v) b

    via-autocorrelation : ∀ d → Td d ≡ total (λ x → gate (p x) (F′ (autocorrelation d x))) (vectors n)
    via-autocorrelation d = total-cong (λ x → pointwise x (p x) refl) (vectors n)
      where
      pointwise : ∀ x c → p x ≡ c → gate (p x) (odd-count n (changes d x) b) ≡ gate (p x) (F′ (autocorrelation d x))
      pointwise x false e rewrite e = refl
      pointwise x true e rewrite e = cong (λ m → odd-count n m b)
        (trans (trans (sym (NP.m+n∸n≡m (changes d x) (2 * autocorrelation d x))) (cong (_∸ 2 * autocorrelation d x) (changes-autocorrelation d x))) (cong (λ w → 2 * w ∸ 2 * autocorrelation d x) (is {weight x} {a} e)))

    nonzero : ∀ d → d ≢ F.zero → Td d ≡ Td (Cyclic.wrap 1)
    nonzero d d≢0 = trans (via-autocorrelation d)
      (trans (same-sums (autocorrelation d) (autocorrelation (Cyclic.wrap 1)) n (autocorrelation≤ d) (autocorrelation≤ (Cyclic.wrap 1))
                p p (vectors n) (vectors n) (λ v → prime-law d d≢0 (λ w A → (w ≡ᵇ a) ∧ (A ≡ᵇ v))) F′)
             (sym (via-autocorrelation (Cyclic.wrap 1))))

    at-zero : Td F.zero ≡ 0
    at-zero = trans (total-cong (λ x → cong (gate (p x)) (trans (cong (λ m → odd-count n m b) (no-changes x)) (odd-count-zero n b))) (vectors n))
                (zero-total (vectors n))
      where
      no-changes : ∀ x → changes F.zero x ≡ 0
      no-changes x = trans (weight-cong (λ t → trans (cong (λ s → x t xor x s) (trans (Cyclic.comm t F.zero) (Cyclic.eta t))) (xor-self (x t)))) (all-false n)
        where
        xor-self : ∀ c → c xor c ≡ false
        xor-self false = refl
        xor-self true = refl
        all-false : ∀ m → weight {m} (λ _ → false) ≡ 0
        all-false zero = refl
        all-false (suc m) = all-false m
      zero-total : ∀ xs → total (λ x → gate (p x) 0) xs ≡ 0
      zero-total [] = refl
      zero-total (x ∷ xs) = trans (cong (_+ total (λ x → gate (p x) 0) xs) (zero-gate (p x))) (zero-total xs)
        where
        zero-gate : ∀ c → gate c 0 ≡ 0
        zero-gate true = refl
        zero-gate false = refl

    collapse : sum Td ≡ suc k * Td (Cyclic.wrap 1)
    collapse = trans (cong (_+ sum (λ i → Td (F.suc i))) at-zero)
      (trans (Σ.sum-cong-≗ {suc k} (λ i → nonzero (F.suc i) (λ ()))) (sum-constant (suc k) (Td (Cyclic.wrap 1))))

  -- Σ_{|x|=a} H(2·runs(x)).
  run-term : ℕ
  run-term = total (λ x → if weight x ≡ᵇ a then odd-count n (2 * runs x) b else 0) (vectors n)

  -- d = 0 gives 0, since c_0 = 0.
  pair-zero : total (λ x → if weight x ≡ᵇ a then odd-count n (changes F.zero x) b else 0) (vectors n) ≡ 0
  pair-zero = at-zero

  -- Every d ≠ 0 gives Σ_{|x|=a} H(c_d(x)) = Σ_{|x|=a} H(2·runs(x)).
  pair-sum : ∀ d → d ≢ F.zero →
    total (λ x → if weight x ≡ᵇ a then odd-count n (changes d x) b else 0) (vectors n) ≡ run-term
  pair-sum d d≢0 = trans (nonzero d d≢0)
    (total-cong (λ x → cong (gate (p x)) (cong (λ m → odd-count n m b) (changes-ends (Cyclic.wrap 1) x))) (vectors n))

  prime-moment :
    2 * total (λ x → if weight x ≡ᵇ a then square-sum x b else 0) (vectors n) + n * (suc k * run-term)
      ≡ 2 * (n * (n * odd-count n a b)) * choose n a
  prime-moment = trans (cong (λ u → 2 * total (λ x → gate (p x) (square-sum x b)) (vectors n) + n * u)
      (sym (trans collapse (cong (suc k *_) (total-cong (λ x → cong (gate (p x)) (cong (λ m → odd-count n m b) (changes-ends (Cyclic.wrap 1) x))) (vectors n))))))
    (averaged a b)

private
  upto-shift : ∀ (g : ℕ → ℕ) N → upto g (suc N) ≡ g 0 + upto (λ β → g (suc β)) N
  upto-shift g zero = refl
  upto-shift g (suc N) = trans (cong (_+ g (suc (suc N))) (upto-shift g N)) (NP.+-assoc (g 0) _ _)

  upto-cong : ∀ {g h : ℕ → ℕ} → (∀ j → j ≤ (suc k) → g j ≡ h j) → upto g (suc k) ≡ upto h (suc k)
  upto-cong {g} {h} e = go (suc k) NP.≤-refl
    where
    go : ∀ M → M ≤ suc k → upto g M ≡ upto h M
    go zero _ = e 0 z≤n
    go (suc M) M≤ = cong₂ _+_ (go M (NP.≤-trans (NP.n≤1+n M) M≤)) (e (suc M) M≤)

-- The number of words of weight w + 1 with β + 1 runs, for w + r = k.
run-law : ℕ → ℕ → ℕ → ℕ
run-law w r β = (n * (choose w β * choose r β)) / suc β

-- Σ_{|x|=w+1} H(2·runs(x)) = Σ_{β ≤ k} N(w + 1, β + 1)·H(2(β + 1)).
by-runs : ∀ w r b → k ≡ w + r →
  run-term (suc w) b ≡ upto (λ β → odd-count n (2 * suc β) b * run-law w r β) (suc k)
by-runs w r b e =
  trans (by-value runs n runs≤ (λ x → weight x ≡ᵇ suc w) (λ B → odd-count n (2 * B) b) (vectors n))
    (trans (upto-shift _ (suc k))
      (trans (cong (λ c → c * count (λ x → (weight x ≡ᵇ suc w) ∧ (runs x ≡ᵇ 0)) (vectors n) + rest) (odd-count-zero n b))
        (upto-cong (λ β _ → cong (odd-count n (2 * suc β) b *_) (exact β)))))
  where
  rest = upto (λ β → odd-count n (2 * suc β) b * count (λ x → (weight x ≡ᵇ suc w) ∧ (runs x ≡ᵇ suc β)) (vectors n)) (suc k)
  exact : ∀ β → count (λ x → (weight x ≡ᵇ suc w) ∧ (runs x ≡ᵇ suc β)) (vectors n) ≡ run-law w r β
  exact β = sym (trans (cong (_/ suc β) (sym (run-count w r β e)))
    (trans (cong (_/ suc β) (NP.*-comm (suc β) c)) (D.m*n/n≡m c (suc β))))
    where
    c = count (λ x → (weight x ≡ᵇ suc w) ∧ (runs x ≡ᵇ suc β)) (vectors n)
