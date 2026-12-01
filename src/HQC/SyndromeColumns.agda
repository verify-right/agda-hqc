{-# OPTIONS --safe --without-K #-}
module HQC.SyndromeColumns where

open import HQC.Byte
import HQC.ReedSolomon as RS
private module R = RS.L
import Algebra.Properties.CommutativeSemigroup R.*-commutativeSemigroup as Mul
open import HQC.Moments using (moment; moment-zero; _^_)
open import HQC.SymbolDistance using (moment-horner; root-at; orbit-at; one-power)
open import HQC.SyndromeDecoder using (powers; orbit)
open import Data.Nat.Base using (suc)
open import Data.Fin.Base as F using (Fin)
import Data.Fin.Properties as FP
open import Data.Vec.Base using (Vec; []; _∷_; replicate; lookup; tabulate)
import Data.Vec.Properties as VP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)

pulse : ∀ {n} → Fin n → Byte → Vec Byte n
pulse {suc n} F.zero e = e ∷ replicate n 0𝔽
pulse (F.suc i) e = 0𝔽 ∷ pulse i e

pulse-moment : ∀ {n} (xs : Vec Byte n) i e j → moment xs (pulse i e) j ≡ e ⊗ (lookup xs i ^ j)
pulse-moment (x ∷ xs) F.zero e j rewrite moment-zero xs j = R.+-identityʳ _
pulse-moment (x ∷ xs) (F.suc i) e j rewrite R.zeroˡ (x ^ j) | R.+-identityˡ (moment xs (pulse i e) j) =
  pulse-moment xs i e j

geometric-syndromes : ∀ {n} p (i : Fin n) e →
  tabulate (λ j → RS.eval (pulse i e) (lookup (powers p α) j)) ≡
  orbit p (lookup (powers n 1𝔽) i) (lookup (powers n 1𝔽) i ⊗ e)
geometric-syndromes {n} p i e = trans (VP.tabulate-cong {f = f} {g = lookup target} row) (VP.tabulate∘lookup target)
  where
  β = lookup (powers n 1𝔽) i
  target = orbit p β (β ⊗ e)
  f = λ j → RS.eval (pulse i e) (lookup (powers p α) j)
  row : ∀ j → f j ≡ lookup target j
  row h = trans (cong (RS.eval (pulse i e)) point)
    (trans (sym (R.*-identityˡ v))
    (trans (cong (_⊗ v) (sym (one-power (suc k))))
    (trans (sym (moment-horner (pulse i e) 1𝔽 (suc k)))
    (trans (pulse-moment (powers n 1𝔽) i e (suc k))
    (trans (R.*-comm e (β ^ suc k))
    (trans (Mul.xy∙z≈y∙xz β (β ^ k) e) (sym (orbit-at β (β ⊗ e) h))))))))
    where
    k = F.toℕ h
    point = trans (cong (lookup (powers p α)) (sym (FP.fromℕ<-toℕ h (FP.toℕ<n h)))) (root-at k (FP.toℕ<n h))
    v = RS.eval (pulse i e) (α ^ suc k)
