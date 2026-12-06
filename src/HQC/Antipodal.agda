{-# OPTIONS --safe --without-K #-}
-- Counting ordered and unordered pairs for a shift exchanging two halves.
open import Data.Nat.Base using (ℕ; suc; _+_)
module HQC.Antipodal (k : ℕ) where

open import Data.Nat.Base using (zero; _*_)
import Data.Nat.Properties as N
open import Data.Fin.Base as F using (Fin; _↑ˡ_; _↑ʳ_)
open import Data.Bool.Base using (_∧_)
import Data.Bool.Properties as B
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (Vector; weight; weight-cong)
import Fourier.CyclicGroup (k + suc k) as C
open import HQC.Runs (k + suc k) using (autocorrelation)

m = suc k

-- Split a word at the boundary between the two finite index ranges.
weight-split : ∀ a b (w : Vector (a + b)) →
  weight w ≡ weight (λ i → w (i ↑ˡ b)) + weight (λ j → w (a ↑ʳ j))
weight-split zero b w = refl
weight-split (suc a) b w = trans (cong (_+_ (if w F.zero then 1 else 0)) (weight-split a b (λ i → w (F.suc i))))
  (sym (N.+-assoc (if w F.zero then 1 else 0) _ _))
  where open import Data.Bool.Base using (if_then_else_)

-- If d swaps corresponding positions in the two halves, each unordered
-- pair is counted once in each direction by the autocorrelation.
paired : ∀ d (x : Vector (m + m)) →
  (∀ i → (i ↑ˡ m) C.⊕ d ≡ m ↑ʳ i) →
  (∀ i → (m ↑ʳ i) C.⊕ d ≡ i ↑ˡ m) →
  autocorrelation d x ≡ 2 * weight (λ i → x (i ↑ˡ m) ∧ x (m ↑ʳ i))
paired d x left right = trans (weight-split m m observed)
  (trans (cong₂ _+_ (weight-cong (λ i → cong (x (i ↑ˡ m) ∧_) (cong x (left i))))
    (weight-cong (λ i → trans (cong (x (m ↑ʳ i) ∧_) (cong x (right i))) (B.∧-comm (x (m ↑ʳ i)) (x (i ↑ˡ m))))))
    (sym (cong (pairweight +_) (N.*-identityˡ pairweight))))
  where
  pairweight = weight (λ i → x (i ↑ˡ m) ∧ x (m ↑ʳ i))
  observed : Vector (m + m)
  observed i = x i ∧ x (i C.⊕ d)

-- The half-turn on a 2m-cycle exchanges the two halves.
open import Data.Nat.Base using (_%_; _<_; z≤n; s≤s)
import Data.Nat.DivMod as D
import Data.Fin.Properties as FP
open import Data.Nat.Tactic.RingSolver using (solve-∀)

private
  half-below : m < m + m
  half-below = N.m<n+m m (s≤s z≤n)

  half-value : F.toℕ (C.wrap m) ≡ m
  half-value = trans (C.repr m) (D.m<n⇒m%n≡m half-below)

  rearrange : ∀ a b → (a + b) + a ≡ b + (a + a)
  rearrange = solve-∀

  first : ∀ i → (i ↑ˡ m) C.⊕ C.wrap m ≡ m ↑ʳ i
  first i = FP.toℕ-injective (trans (C.repr (F.toℕ (i ↑ˡ m) + F.toℕ (C.wrap m)))
    (trans (cong (λ z → z % (m + m)) (cong₂ _+_ (FP.toℕ-↑ˡ i m) half-value))
    (trans (cong (λ z → z % (m + m)) (N.+-comm (F.toℕ i) m))
    (trans (D.m<n⇒m%n≡m (N.+-monoʳ-< m (FP.toℕ<n i))) (sym (FP.toℕ-↑ʳ m i))))))

  second : ∀ i → (m ↑ʳ i) C.⊕ C.wrap m ≡ i ↑ˡ m
  second i = FP.toℕ-injective (trans (C.repr (F.toℕ (m ↑ʳ i) + F.toℕ (C.wrap m)))
    (trans (cong (λ z → z % (m + m)) (cong₂ _+_ (FP.toℕ-↑ʳ m i) half-value))
    (trans (cong (λ z → z % (m + m)) (rearrange m (F.toℕ i)))
    (trans (D.[m+n]%n≡m%n (F.toℕ i) (m + m))
    (trans (D.m<n⇒m%n≡m (N.<-≤-trans (FP.toℕ<n i) (N.m≤m+n m m))) (sym (FP.toℕ-↑ˡ i m)))))))

antipodal : ∀ (x : Vector (m + m)) →
  autocorrelation (C.wrap m) x ≡ 2 * weight (λ i → x (i ↑ˡ m) ∧ x (m ↑ʳ i))
antipodal x = paired (C.wrap m) x first second
