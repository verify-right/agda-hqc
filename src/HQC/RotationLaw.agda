{-# OPTIONS --safe --without-K #-}
-- A uniformly random rotation preserves the uniform law on a weight shell.
--
-- For u uniform of weight 1 and e uniform of weight b, independent, the
-- cyclic product u·e is uniform of weight b: for every function g on
-- words (`rotation-law`),
--   Σ_{|u|=1} Σ_{|e|=b} g(u·e) = n · Σ_{|e|=b} g(e).
-- Proof: a word of weight 1 is a unit vector δ_s (`unit`), δ_s·e is the
-- rotation i ↦ e(i − s) (`act-unit`), and a rotation is a coordinate
-- permutation, which preserves weight and sums over all words
-- (`Probability.WordSums.sum-permute`, `FixedWeight.weight-permute`).
--
-- `noise-rotation` lifts this to the noise x₁·r₁ + x₂·r₂ + u·e: every
-- statistic of it sums to n times the same statistic of
-- x₁·r₁ + x₂·r₂ + e. So the moments in `HQC.NoiseMomentsPrime` are those
-- of the actual HQC noise (`HQC.NoiseMomentsPrime.actual-first`, …).
open import Data.Nat.Base using (ℕ; suc)
module HQC.RotationLaw (predN : ℕ) where

open import Data.Nat.Base as ℕ using (zero; _+_; _*_; _≡ᵇ_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; _∧_; _xor_; if_then_else_)
import Data.Bool.Base as B
open import Data.Fin.Base as F using (Fin)
open import Data.Fin.Permutation using (_⟨$⟩ʳ_)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; cartesianProduct)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Probability.FixedWeight using (Vector; weight; tail; vectors; count; total; total-cong; choose; fixed-weight-count; weight-cong; weight-permute)
open import Probability.WordSums using (Extensional; sum-permute; total-vectors)
open import Probability.ListTotals using (total-cartesian; total-filterᵇ; total-gated; total-scale)
import Fourier.CyclicGroup predN as Cyclic
open Cyclic using (_⊕_; neg)
open import Coding.Binary using (R; delta)
import Algebra.FiniteSums R as S
import Coding.CommutingShifts R as Shifts
module Shift = Shifts.GroupAction Cyclic.cyclic
open import HQC.SecondMoment predN using (translate)
open import HQC.NoiseMoments predN using (n; fixed; pairs; term)

-- A word of weight 0 is zero.
zero-word : ∀ {m} (u : Vector m) → weight u ≡ 0 → ∀ t → u t ≡ false
zero-word {suc m} u e = go (u F.zero) refl e
  where
  go : ∀ b → u F.zero ≡ b → (if b then 1 else 0) + weight (tail u) ≡ 0 → ∀ t → u t ≡ false
  go false eq e F.zero = eq
  go false eq e (F.suc t) = zero-word (tail u) e t
  go true eq ()

-- A word of weight 1 is a unit vector.
unit : ∀ {m} (u : Vector m) → weight u ≡ 1 → Σ[ s ∈ Fin m ] (∀ t → u t ≡ delta s t)
unit {suc m} u e = go (u F.zero) refl e
  where
  go : ∀ b → u F.zero ≡ b → (if b then 1 else 0) + weight (tail u) ≡ 1 → Σ[ s ∈ Fin (suc m) ] (∀ t → u t ≡ delta s t)
  go true eq e = F.zero , λ { F.zero → eq ; (F.suc t) → zero-word (tail u) (NP.suc-injective e) t }
  go false eq e with unit (tail u) e
  ... | s , h = F.suc s , λ { F.zero → eq ; (F.suc t) → h t }

-- δ_s·e is the rotation i ↦ e(i − s).
act-unit : ∀ (u : Vector n) s → (∀ t → u t ≡ delta s t) → ∀ e i → Shift.F.act u e i ≡ e (neg s ⊕ i)
act-unit u s h e i = trans (S.sum-cong n _ _ (λ t → cong (_∧ e (neg t ⊕ i)) (h t))) (S.select n s (λ t → e (neg t ⊕ i)))

-- Rotating e by s preserves the weight-b sum of any g.
rotate-total : ∀ s b (g : Vector n → ℕ) → Extensional g →
  total (λ e → if weight e ≡ᵇ b then g (λ i → e (neg s ⊕ i)) else 0) (vectors n)
    ≡ total (λ e → if weight e ≡ᵇ b then g e else 0) (vectors n)
rotate-total s b g ext =
  trans (total-cong (λ e → cong (λ w → if w ≡ᵇ b then g (λ i → e (neg s ⊕ i)) else 0) (sym (weight-permute (translate s) e))) (vectors n))
  (trans (total-vectors G′) (trans (sum-permute (translate s) G ext-G) (sym (total-vectors G))))
  where
  G : Vector n → ℕ
  G v = if weight v ≡ᵇ b then g v else 0
  G′ : Vector n → ℕ
  G′ e = G (λ i → e (translate s ⟨$⟩ʳ i))
  ext-G : Extensional G
  ext-G {u} {v} p = cong₂ (λ w x → if w ≡ᵇ b then x else 0) (weight-cong p) (ext p)

private
  is : ∀ {u v} → (u ≡ᵇ v) ≡ true → u ≡ v
  is {u} {v} e = NP.≡ᵇ⇒≡ u v (subst B.T (sym e) _)

  choose-one : ∀ m → choose m 1 ≡ m
  choose-one zero = refl
  choose-one (suc m) = cong suc (choose-one m)

-- Σ_{|u|=1} Σ_{|e|=b} g(u·e) = n · Σ_{|e|=b} g(e).
rotation-law : ∀ b (g : Vector n → ℕ) → Extensional g → total (λ s → g (term s)) (pairs 1 b) ≡ n * total g (fixed b)
rotation-law b g ext =
  trans (total-cartesian (λ s → g (term s)) (fixed 1) (fixed b))
  (trans (total-filterᵇ (λ u → weight u ≡ᵇ 1) _ (vectors n))
  (trans (total-gated (λ u → weight u ≡ᵇ 1) _ (total g (fixed b)) each (vectors n))
         (cong (_* total g (fixed b)) (trans (fixed-weight-count n 1) (choose-one n)))))
  where
  each : ∀ u → (weight u ≡ᵇ 1) ≡ true → total (λ e → g (Shift.F.act u e)) (fixed b) ≡ total g (fixed b)
  each u w with unit u (is w)
  ... | s , h = trans (total-filterᵇ (λ e → weight e ≡ᵇ b) _ (vectors n))
    (trans (total-cong (λ e → cong (λ x → if weight e ≡ᵇ b then x else 0) (ext (act-unit u s h e))) (vectors n))
    (trans (rotate-total s b g ext) (sym (total-filterᵇ (λ e → weight e ≡ᵇ b) g (vectors n)))))

------------------------------------------------------------------------
-- The HQC noise x₁·r₁ + x₂·r₂ + e.

Actual : Set
Actual = ((Vector n × Vector n) × (Vector n × Vector n)) × Vector n

actual : ℕ → ℕ → ℕ → ℕ → ℕ → List Actual
actual a₁ b₁ a₂ b₂ b₃ = cartesianProduct (cartesianProduct (pairs a₁ b₁) (pairs a₂ b₂)) (fixed b₃)

actual-word : Actual → Vector n
actual-word ((s₁ , s₂) , e) i = (term s₁ i xor term s₂ i) xor e i

-- Every statistic of x₁·r₁ + x₂·r₂ + u·e sums to n times that of x₁·r₁ + x₂·r₂ + e.
noise-rotation : ∀ a₁ b₁ a₂ b₂ b₃ (g : Vector n → ℕ) → Extensional g →
  total (λ s → g (λ i → (term (proj₁ (proj₁ s)) i xor term (proj₂ (proj₁ s)) i) xor term (proj₂ s) i))
        (cartesianProduct (cartesianProduct (pairs a₁ b₁) (pairs a₂ b₂)) (pairs 1 b₃))
    ≡ n * total (λ s → g (actual-word s)) (actual a₁ b₁ a₂ b₂ b₃)
noise-rotation a₁ b₁ a₂ b₂ b₃ g ext =
  trans (total-cartesian _ (cartesianProduct (pairs a₁ b₁) (pairs a₂ b₂)) (pairs 1 b₃))
  (trans (total-cong (λ p → rotation-law b₃ (λ e → g (λ i → (term (proj₁ p) i xor term (proj₂ p) i) xor e i))
                              (λ q → ext (λ i → cong ((term (proj₁ p) i xor term (proj₂ p) i) xor_) (q i))))
                     (cartesianProduct (pairs a₁ b₁) (pairs a₂ b₂)))
  (trans (total-scale n _ (cartesianProduct (pairs a₁ b₁) (pairs a₂ b₂)))
         (cong (n *_) (sym (total-cartesian (λ s → g (actual-word s)) (cartesianProduct (pairs a₁ b₁) (pairs a₂ b₂)) (fixed b₃))))))
