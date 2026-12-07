{-# OPTIONS --safe --without-K #-}
-- A nonzero reciprocal term plus a fixed offset has at most one nonzero root.
module HQC.BMPivotScalar where

open import HQC.Byte
open import HQC.Field using (inverse-law; xor-zero)
open import HQC.Moments using (cancel-factor)
import HQC.ReedSolomon as RS
private module R = RS.L
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)

private
  cleared : ∀ a b x → x ≢ 0𝔽 → (a ⊗ inverse x) ⊕ b ≡ 0𝔽 → b ⊗ x ≡ a
  cleared a b x nz eq = trans (cong (_⊗ x) (sym (xor-zero (a ⊗ inverse x) b eq)))
    (trans (R.*-assoc a (inverse x) x)
      (trans (cong (a ⊗_) (trans (R.*-comm (inverse x) x) (inverse-law x nz))) (R.*-identityʳ a)))

  offset-nonzero : ∀ a b x → a ≢ 0𝔽 → x ≢ 0𝔽 → (a ⊗ inverse x) ⊕ b ≡ 0𝔽 → b ≢ 0𝔽
  offset-nonzero a b x anz xnz eq bz = anz (trans (sym (cleared a b x xnz eq))
    (trans (cong (_⊗ x) bz) (R.zeroˡ x)))

-- If a ≠ 0, the equation a/x + b = 0 admits at most one nonzero x.
pivot-unique : ∀ a b x y → a ≢ 0𝔽 → x ≢ 0𝔽 → y ≢ 0𝔽 →
  (a ⊗ inverse x) ⊕ b ≡ 0𝔽 → (a ⊗ inverse y) ⊕ b ≡ 0𝔽 → x ≡ y
pivot-unique a b x y anz xnz ynz ex ey = xor-zero x y
  (cancel-factor (x ⊕ y) b (offset-nonzero a b x anz xnz ex)
    (trans (R.*-comm (x ⊕ y) b)
      (trans (R.distribˡ b x y)
        (trans (cong (λ z → z ⊕ (b ⊗ y)) (cleared a b x xnz ex))
          (trans (cong (a ⊕_) (cleared a b y ynz ey)) (R.-‿inverseʳ a))))))
