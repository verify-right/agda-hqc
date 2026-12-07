{-# OPTIONS --safe --without-K #-}
-- Product form of the first Lagrange cardinal weight.
module HQC.BMBarycentricProduct where

open import HQC.Byte
open import HQC.Field using (ring; Distinct; inverse-law)
open import HQC.Moments using (cancel-factor)
import HQC.ReedSolomon as RS
private module R = RS.L
import Polynomial.Newton ring as Newton
import HQC.BMInterpolationWeights as W
open import Algebra.FiniteSums ring using (sum; sum-cong; sum-zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)

-- Monic root-polynomial of (X - x) over the supplied nodes.
root-polynomial : ∀ {n} → Vec Byte n → Vec Byte (suc n)
root-polynomial [] = 1𝔽 ∷ []
root-polynomial (x ∷ xs) = Newton.join x 0𝔽 (root-polynomial xs)

factor-root-polynomial : ∀ {n} → Vec Byte n → Byte → Byte
factor-root-polynomial [] z = 1𝔽
factor-root-polynomial (x ∷ xs) z = (z ⊕ x) ⊗ factor-root-polynomial xs z

root-polynomial-eval : ∀ {n} (xs : Vec Byte n) z → RS.eval (root-polynomial xs) z ≡ factor-root-polynomial xs z
root-polynomial-eval [] z rewrite R.zeroʳ z | R.+-identityʳ 1𝔽 = refl
root-polynomial-eval (x ∷ xs) z = trans (Newton.eval-join x 0𝔽 (root-polynomial xs) z)
  (trans (R.+-identityˡ ((z ⊕ x) ⊗ RS.eval (root-polynomial xs) z))
    (cong ((z ⊕ x) ⊗_) (root-polynomial-eval xs z)))

-- Every supplied node is a root, without a distinctness assumption.
root-polynomial-root : ∀ {n} (xs : Vec Byte n) (i : Fin n) → RS.eval (root-polynomial xs) (lookup xs i) ≡ 0𝔽
root-polynomial-root (x ∷ xs) F.zero = trans (root-polynomial-eval (x ∷ xs) x)
  (trans (cong (_⊗ factor-root-polynomial xs x) (R.-‿inverseʳ x)) (R.zeroˡ (factor-root-polynomial xs x)))
root-polynomial-root (x ∷ xs) (F.suc i) = trans (Newton.eval-join x 0𝔽 (root-polynomial xs) (lookup xs i))
  (trans (cong (λ y → 0𝔽 ⊕ ((lookup xs i ⊕ x) ⊗ y)) (root-polynomial-root xs i))
    (trans (cong (0𝔽 ⊕_) (R.zeroʳ (lookup xs i ⊕ x))) (R.+-identityˡ 0𝔽)))

private
  last-join : ∀ {n} r a (p : Vec Byte (suc n)) → RS.last (Newton.join r a p) ≡ RS.last p
  last-join r a (b ∷ []) = refl
  last-join r a (b ∷ c ∷ p) = last-join r b (c ∷ p)

root-polynomial-monic : ∀ {n} (xs : Vec Byte n) → RS.last (root-polynomial xs) ≡ 1𝔽
root-polynomial-monic [] = refl
root-polynomial-monic (x ∷ xs) = trans (last-join x 0𝔽 (root-polynomial xs)) (root-polynomial-monic xs)

module First {t : ℕ} (β : Byte) (xs : Vec Byte t) (distinct : Distinct (β ∷ xs)) where
  module L = W.Leading (β ∷ xs) (RS.units (β ∷ xs) distinct)
  d = factor-root-polynomial xs β
  w = L.weight F.zero

  private
    tail-zero : sum t (λ i → RS.eval (root-polynomial xs) (lookup xs i) ⊗ L.weight (F.suc i)) ≡ 0𝔽
    tail-zero = trans (sum-cong t _ _ (λ i → trans
      (cong (_⊗ L.weight (F.suc i)) (root-polynomial-root xs i))
      (R.zeroˡ (L.weight (F.suc i))))) (sum-zero t)

    unit-product : d ⊗ w ≡ 1𝔽
    unit-product = trans (cong (_⊗ w) (sym (root-polynomial-eval xs β)))
      (trans (sym (trans (cong ((RS.eval (root-polynomial xs) β ⊗ w) ⊕_) tail-zero)
        (R.+-identityʳ (RS.eval (root-polynomial xs) β ⊗ w))))
        (trans (L.C.coefficient-sum (root-polynomial xs) (F.fromℕ t)) (root-polynomial-monic xs)))

  denominator-nonzero : d ≢ 0𝔽
  denominator-nonzero zero-d = one≢zero (trans (sym unit-product)
    (trans (cong (_⊗ w) zero-d) (R.zeroˡ w)))
    where
    one≢zero : 1𝔽 ≢ 0𝔽
    one≢zero ()

  -- The cardinal leading coefficient is the inverse of the product of gaps.
  weight-is-inverse : w ≡ inverse d
  weight-is-inverse = trans (sym (R.*-identityʳ w))
    (trans (cong (w ⊗_) (sym (inverse-law d denominator-nonzero)))
      (trans (sym (R.*-assoc w d (inverse d)))
        (trans (cong (_⊗ inverse d) (trans (R.*-comm w d) unit-product)) (R.*-identityˡ (inverse d)))))
