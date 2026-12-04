{-# OPTIONS --safe --without-K #-}
-- Exact moments of the weight of the HQC noise
--   z = x₁·r₁ + x₂·r₂ + x₃·r₃,   |xₖ| = aₖ, |rₖ| = bₖ, all independent and uniform,
-- over the product of the fixed-weight sample lists (`noise`).
--
-- Characters of one product term (`term-single`, `term-pair`):
--   χ(z_i)       = C(n, a)·(C(n, b) − 2H(a)),
--   χ(z_i ⊕ z_j) = C(n, a)·C(n, b) − 2·Σ_{|x|=a} H(c_{j−i}(x)),
-- with H and c_d as in `HQC.SecondMoment`. Independent terms multiply
-- characters (agda-probability `Characters.xor-character`), so the
-- characters of z are products (`noise-single`, `noise-pair`), and
-- `Characters.first-character` / `second-character` give the moments.
--
-- HQC noise x·r₂ + y·r₁ + e is the case (a₁, b₁) = (ω, ω_r),
-- (a₂, b₂) = (ω, ω_r), and a₃ = 1, b₃ = ω_e: e enters as u·e with u
-- uniform of weight 1, a uniformly random rotation of e. By
-- `HQC.RotationLaw.noise-rotation`, every statistic of this noise sums to
-- n times that of x·r₂ + y·r₁ + e.
open import Data.Nat.Base using (ℕ; suc)
module HQC.NoiseMoments (predN : ℕ) where

open import Data.Nat.Base as ℕ using (zero; _≡ᵇ_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_; _*_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (Bool; true; false; _∧_; _xor_; if_then_else_)
open import Data.Fin.Base as F using (Fin)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; length; filterᵇ; cartesianProduct)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Probability.FixedWeight using (Vector; weight; vectors; count; total; total-cong; choose; fixed-weight-count)
open import Probability.WordMoments using (odd-count)
open import Probability.Characters
  using (χ; χ-count; χ-cong; xor-character; totalℤ; totalℤ-filterᵇ; χ-cartesian; count-filterᵇ; length-filterᵇ; totalℤ-affine)
import Fourier.CyclicGroup predN as Cyclic
open Cyclic using (_⊕_; neg)
open import Coding.Binary using (R)
import Coding.CommutingShifts R as Shifts
module Shift = Shifts.GroupAction Cyclic.cyclic
open import HQC.SecondMoment predN using (changes; single; pair)

n = suc predN

-- Words of weight a.
fixed : ℕ → List (Vector n)
fixed a = filterᵇ (λ x → weight x ≡ᵇ a) (vectors n)

-- (key, multiplier) pairs of one product term.
pairs : ℕ → ℕ → List (Vector n × Vector n)
pairs a b = cartesianProduct (fixed a) (fixed b)

term : Vector n × Vector n → Vector n
term s = Shift.F.act (proj₁ s) (proj₂ s)

private
  χ-by-count : ∀ {A : Set} (p : A → Bool) xs → χ p xs ≡ + length xs - + 2 * + count p xs
  χ-by-count p xs = trans (sym (cancel (χ p xs) (+ 2 * + count p xs))) (cong (_- + 2 * + count p xs) (χ-count p xs))
    where
    cancel : ∀ c t → (c + t) - t ≡ c
    cancel = solve-∀

  length-fixed : ∀ b → length (fixed b) ≡ choose n b
  length-fixed b = trans (length-filterᵇ _ (vectors n)) (fixed-weight-count n b)

  is : ∀ {u v} → (u ≡ᵇ v) ≡ true → u ≡ v
  is {u} {v} e = NP.≡ᵇ⇒≡ u v (subst Data.Bool.Base.T (sym e) _)
    where import Data.Bool.Base

  -- χ over fixed b of an event, from its count over all words.
  inner : ∀ b (p : Vector n → Bool) k → count (λ r → (weight r ≡ᵇ b) ∧ p r) (vectors n) ≡ k →
    χ p (fixed b) ≡ + choose n b - + 2 * + k
  inner b p k e = trans (χ-by-count p (fixed b))
    (cong₂ (λ l c → + l - + 2 * + c) (length-fixed b) (trans (count-filterᵇ _ p (vectors n)) e))

  constant-total : ∀ (q : Vector n → Bool) c xs → total (λ x → if q x then c else 0) xs ≡ count q xs ℕ.* c
  constant-total q c [] = refl
  constant-total q c (x ∷ xs) with q x
  ... | true = cong (c ℕ.+_) (constant-total q c xs)
  ... | false = constant-total q c xs

  totalℤ-cong : ∀ {g h : Vector n → ℤ} → (∀ x → g x ≡ h x) → ∀ xs → totalℤ g xs ≡ totalℤ h xs
  totalℤ-cong e [] = refl
  totalℤ-cong e (x ∷ xs) = cong₂ _+_ (e x) (totalℤ-cong e xs)

  regroup : ∀ a b c d e f → ((a xor b) xor c) xor ((d xor e) xor f) ≡ ((a xor d) xor (b xor e)) xor (c xor f)
  regroup false false false false false false = refl
  regroup false false false false false true = refl
  regroup false false false false true false = refl
  regroup false false false false true true = refl
  regroup false false false true false false = refl
  regroup false false false true false true = refl
  regroup false false false true true false = refl
  regroup false false false true true true = refl
  regroup false false true false false false = refl
  regroup false false true false false true = refl
  regroup false false true false true false = refl
  regroup false false true false true true = refl
  regroup false false true true false false = refl
  regroup false false true true false true = refl
  regroup false false true true true false = refl
  regroup false false true true true true = refl
  regroup false true false false false false = refl
  regroup false true false false false true = refl
  regroup false true false false true false = refl
  regroup false true false false true true = refl
  regroup false true false true false false = refl
  regroup false true false true false true = refl
  regroup false true false true true false = refl
  regroup false true false true true true = refl
  regroup false true true false false false = refl
  regroup false true true false false true = refl
  regroup false true true false true false = refl
  regroup false true true false true true = refl
  regroup false true true true false false = refl
  regroup false true true true false true = refl
  regroup false true true true true false = refl
  regroup false true true true true true = refl
  regroup true false false false false false = refl
  regroup true false false false false true = refl
  regroup true false false false true false = refl
  regroup true false false false true true = refl
  regroup true false false true false false = refl
  regroup true false false true false true = refl
  regroup true false false true true false = refl
  regroup true false false true true true = refl
  regroup true false true false false false = refl
  regroup true false true false false true = refl
  regroup true false true false true false = refl
  regroup true false true false true true = refl
  regroup true false true true false false = refl
  regroup true false true true false true = refl
  regroup true false true true true false = refl
  regroup true false true true true true = refl
  regroup true true false false false false = refl
  regroup true true false false false true = refl
  regroup true true false false true false = refl
  regroup true true false false true true = refl
  regroup true true false true false false = refl
  regroup true true false true false true = refl
  regroup true true false true true false = refl
  regroup true true false true true true = refl
  regroup true true true false false false = refl
  regroup true true true false false true = refl
  regroup true true true false true false = refl
  regroup true true true false true true = refl
  regroup true true true true false false = refl
  regroup true true true true false true = refl
  regroup true true true true true false = refl
  regroup true true true true true true = refl

-- χ(z_i) for one product term.
term-single : ∀ a b i →
  χ (λ s → term s i) (pairs a b) ≡ + choose n a * (+ choose n b - + 2 * + odd-count n a b)
term-single a b i =
  trans (χ-cartesian (λ x r → Shift.F.act x r i) (fixed a) (fixed b))
    (trans (totalℤ-filterᵇ _ _ (vectors n))
      (trans (totalℤ-cong (λ x → cong (λ u → if weight x ≡ᵇ a then u else + 0) (inner b (λ r → Shift.F.act x r i) (odd-count n (weight x) b) (single x b i))) (vectors n))
        (trans (totalℤ-affine (λ x → weight x ≡ᵇ a) (+ choose n b) (λ x → odd-count n (weight x) b) (vectors n))
          (trans (cong₂ (λ k t → + k * + choose n b - + 2 * + t) (fixed-weight-count n a)
                    (trans (total-cong (λ x → same x (weight x ≡ᵇ a) refl) (vectors n))
                      (trans (constant-total _ (odd-count n a b) (vectors n)) (cong (ℕ._* odd-count n a b) (fixed-weight-count n a)))))
            (trans (cong (λ t → + choose n a * + choose n b - + 2 * t) (ZP.pos-* (choose n a) (odd-count n a b)))
              (tidy (+ choose n a) (+ choose n b) (+ odd-count n a b)))))))
  where
  same : ∀ x c → (weight x ≡ᵇ a) ≡ c → (if weight x ≡ᵇ a then odd-count n (weight x) b else 0) ≡ (if weight x ≡ᵇ a then odd-count n a b else 0)
  same x false e rewrite e = refl
  same x true e rewrite e = cong (λ m → odd-count n m b) (is e)
  tidy : ∀ A B H → A * B - + 2 * (A * H) ≡ A * (B - + 2 * H)
  tidy = solve-∀

-- Σ_{|x|=a} H(c_d(x)).
pair-total : ℕ → ℕ → Fin n → ℕ
pair-total a b d = total (λ x → if weight x ≡ᵇ a then odd-count n (changes d x) b else 0) (vectors n)

-- χ(z_i ⊕ z_j) for one product term.
term-pair : ∀ a b i j →
  χ (λ s → term s i xor term s j) (pairs a b) ≡ + choose n a * + choose n b - + 2 * + pair-total a b (neg i ⊕ j)
term-pair a b i j =
  trans (χ-cartesian (λ x r → Shift.F.act x r i xor Shift.F.act x r j) (fixed a) (fixed b))
    (trans (totalℤ-filterᵇ _ _ (vectors n))
      (trans (totalℤ-cong (λ x → cong (λ u → if weight x ≡ᵇ a then u else + 0)
                (inner b (λ r → Shift.F.act x r i xor Shift.F.act x r j) (odd-count n (changes (neg i ⊕ j) x) b) (pair x b i j))) (vectors n))
        (trans (totalℤ-affine (λ x → weight x ≡ᵇ a) (+ choose n b) (λ x → odd-count n (changes (neg i ⊕ j) x) b) (vectors n))
          (cong (λ k → + k * + choose n b - + 2 * + pair-total a b (neg i ⊕ j)) (fixed-weight-count n a)))))

------------------------------------------------------------------------
-- The noise: three independent product terms.

Sample : Set
Sample = ((Vector n × Vector n) × (Vector n × Vector n)) × (Vector n × Vector n)

noise : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List Sample
noise a₁ b₁ a₂ b₂ a₃ b₃ = cartesianProduct (cartesianProduct (pairs a₁ b₁) (pairs a₂ b₂)) (pairs a₃ b₃)

word : Sample → Vector n
word ((s₁ , s₂) , s₃) i = (term s₁ i xor term s₂ i) xor term s₃ i

noise-single : ∀ a₁ b₁ a₂ b₂ a₃ b₃ i →
  χ (λ s → word s i) (noise a₁ b₁ a₂ b₂ a₃ b₃)
    ≡ (χ (λ s → term s i) (pairs a₁ b₁) * χ (λ s → term s i) (pairs a₂ b₂)) * χ (λ s → term s i) (pairs a₃ b₃)
noise-single a₁ b₁ a₂ b₂ a₃ b₃ i =
  trans (xor-character (λ s → term (proj₁ s) i xor term (proj₂ s) i) (λ s → term s i) (cartesianProduct (pairs a₁ b₁) (pairs a₂ b₂)) (pairs a₃ b₃))
    (cong (_* χ (λ s → term s i) (pairs a₃ b₃)) (xor-character (λ s → term s i) (λ s → term s i) (pairs a₁ b₁) (pairs a₂ b₂)))

noise-pair : ∀ a₁ b₁ a₂ b₂ a₃ b₃ i j →
  χ (λ s → word s i xor word s j) (noise a₁ b₁ a₂ b₂ a₃ b₃)
    ≡ (χ (λ s → term s i xor term s j) (pairs a₁ b₁) * χ (λ s → term s i xor term s j) (pairs a₂ b₂)) * χ (λ s → term s i xor term s j) (pairs a₃ b₃)
noise-pair a₁ b₁ a₂ b₂ a₃ b₃ i j =
  trans (χ-cong (λ s → regroup (term (proj₁ (proj₁ s)) i) (term (proj₂ (proj₁ s)) i) (term (proj₂ s) i)
                               (term (proj₁ (proj₁ s)) j) (term (proj₂ (proj₁ s)) j) (term (proj₂ s) j)) (noise a₁ b₁ a₂ b₂ a₃ b₃))
    (trans (xor-character (λ s → (term (proj₁ s) i xor term (proj₁ s) j) xor (term (proj₂ s) i xor term (proj₂ s) j)) (λ s → term s i xor term s j)
              (cartesianProduct (pairs a₁ b₁) (pairs a₂ b₂)) (pairs a₃ b₃))
      (cong (_* χ (λ s → term s i xor term s j) (pairs a₃ b₃))
        (xor-character (λ s → term s i xor term s j) (λ s → term s i xor term s j) (pairs a₁ b₁) (pairs a₂ b₂))))
