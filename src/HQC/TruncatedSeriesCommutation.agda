{-# OPTIONS --safe --without-K #-}
module HQC.TruncatedSeriesCommutation where
open import HQC.Byte
import HQC.ReedSolomon as RS
private module R = RS.L
open import HQC.TruncatedSeries using (conv)
open import Data.Nat.Base using (zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≗_; refl)

conv-zero : ∀ {n} (p : Vec Byte n) → conv p (λ _ → 0𝔽) ≗ (λ _ → 0𝔽)
conv-zero {zero} [] j = refl
conv-zero {suc n} (a ∷ p) zero rewrite R.zeroʳ a = refl
conv-zero {suc n} (a ∷ p) (suc j) rewrite R.zeroʳ a | conv-zero {n} p j = refl
open import HQC.TruncatedSeries using (scaleS; delay; delay-cong; on-sum; on-scale; on-delay)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong; cong₂)

conv-commute : ∀ {m n} (p : Vec Byte m) (q : Vec Byte n) y →
  conv p (conv q y) ≗ conv q (conv p y)
conv-commute {zero} [] q y j = sym (conv-zero q j)
conv-commute {suc m} {n} (a ∷ p) q y j =
  trans (cong ((a ⊗ conv q y j) ⊕_) (delay-cong (conv-commute {m} {n} p q y) j))
    (sym (trans (on-sum q (scaleS a y) (delay (conv p y)) j)
      (cong₂ _⊕_ (on-scale q a y j) (on-delay q (conv p y) j))))
