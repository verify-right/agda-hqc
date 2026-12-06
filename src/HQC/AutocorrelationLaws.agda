{-# OPTIONS --safe --without-K #-}
-- Elementary laws of cyclic binary autocorrelation.
-- Sendrier and Vasseur, https://eprint.iacr.org/2020/1232, §2.
open import Data.Nat.Base using (ℕ; suc)
module HQC.AutocorrelationLaws (predN : ℕ) where

open import Data.Fin.Base as F using (Fin)
open import Data.Fin.Permutation using (_⟨$⟩ʳ_)
open import Data.Bool.Base using (_∧_)
import Data.Bool.Properties as B
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (Vector; weight; weight-cong; weight-permute)
import Fourier.CyclicGroup predN as C
open import Fourier.Enumeration using (Group)
open import HQC.Runs predN using (n; autocorrelation)

-- The zero shift counts each one exactly once.
zero-shift : ∀ (x : Vector n) → autocorrelation F.zero x ≡ weight x
zero-shift x = weight-cong (λ t → trans (cong (x t ∧_) (cong x (trans (C.comm t F.zero) (C.eta t)))) (B.∧-idem (x t)))

-- Reversing a shift reverses each ordered pair. Translation is a
-- permutation even for composite cycle lengths.
reverse-shift : ∀ d (x : Vector n) → autocorrelation (C.neg d) x ≡ autocorrelation d x
reverse-shift d x = trans (sym (weight-permute μ y)) (weight-cong point)
  where
  μ = Group.translate C.cyclic d
  y : Vector n
  y t = x t ∧ x (t C.⊕ C.neg d)
  cancel : ∀ t → (d C.⊕ t) C.⊕ C.neg d ≡ t
  cancel t = trans (cong (C._⊕ C.neg d) (C.comm d t))
    (trans (C.assoc t d (C.neg d)) (trans (cong (t C.⊕_) (trans (C.comm d (C.neg d)) (C.inv d)))
      (trans (C.comm t F.zero) (C.eta t))))
  point : ∀ t → y (μ ⟨$⟩ʳ t) ≡ x t ∧ x (t C.⊕ d)
  point t = trans (cong₂ _∧_ (cong x (C.comm d t)) (cong x (cancel t))) (B.∧-comm (x (t C.⊕ d)) (x t))
