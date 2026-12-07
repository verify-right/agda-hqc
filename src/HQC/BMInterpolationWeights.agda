{-# OPTIONS --safe --without-K #-}
-- Coefficient form of interpolation through cardinal polynomials.
module HQC.BMInterpolationWeights where

open import HQC.Byte
open import HQC.Field using (ring)
import HQC.ReedSolomon as RS
private module R = RS.L
import Polynomial.Newton ring as Newton
open import Algebra.FiniteSums ring using (sum; sum-cong; sum-zero; sum-add; sum-mulˡ; delta; delta-sym; select)
import Algebra.Properties.CommutativeSemigroup R.*-commutativeSemigroup as Mul
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
import Data.Fin.Properties
import Data.Vec.Properties
open import Data.Vec.Base using (Vec; []; _∷_; head; tail; lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

-- A finite weighted sum of equally sized coefficient vectors.
mix : ∀ {w} (n : ℕ) → (Fin w → Vec Byte n) → (Fin w → Byte) → Vec Byte n
mix {w} zero ps a = []
mix {w} (suc n) ps a = sum w (λ i → a i ⊗ head (ps i)) ∷ mix n (λ i → tail (ps i)) a

private
  eval-empty : (p : Vec Byte zero) → ∀ x → RS.eval p x ≡ 0𝔽
  eval-empty [] x = refl

  eval-cons : ∀ {n} (p : Vec Byte (suc n)) x → RS.eval p x ≡ head p ⊕ (x ⊗ RS.eval (tail p) x)
  eval-cons (c ∷ cs) x = refl

-- Evaluation commutes with the finite linear combination.
eval-mix : ∀ {w} n (ps : Fin w → Vec Byte n) a x →
  RS.eval (mix n ps a) x ≡ sum w (λ i → a i ⊗ RS.eval (ps i) x)
eval-mix {w} zero ps a x = sym (trans (sum-cong w _ _ (λ i → trans (cong (a i ⊗_) (eval-empty (ps i) x)) (R.zeroʳ (a i)))) (sum-zero w))
eval-mix {w} (suc n) ps a x = trans (cong (_ ⊕_) (cong (x ⊗_) (eval-mix n (λ i → tail (ps i)) a x)))
  (trans (cong (_ ⊕_) (sym (sum-mulˡ w x _)))
    (trans (sym (sum-add w _ _)) (sum-cong w _ _ term)))
  where
  term : ∀ i → (a i ⊗ head (ps i)) ⊕ (x ⊗ (a i ⊗ RS.eval (tail (ps i)) x)) ≡ a i ⊗ RS.eval (ps i) x
  term i = trans (cong ((a i ⊗ head (ps i)) ⊕_) (Mul.x∙yz≈y∙xz x (a i) (RS.eval (tail (ps i)) x)))
    (trans (sym (R.distribˡ (a i) (head (ps i)) (x ⊗ RS.eval (tail (ps i)) x)))
      (cong (a i ⊗_) (sym (eval-cons (ps i) x))))

lookup-mix : ∀ {w n} (ps : Fin w → Vec Byte n) a (j : Fin n) →
  lookup (mix n ps a) j ≡ sum w (λ i → a i ⊗ lookup (ps i) j)
lookup-mix {w} {n = suc n} ps a F.zero = sum-cong w _ _ (λ i → cong (a i ⊗_) (head-lookup (ps i)))
  where
  head-lookup : ∀ {n} (p : Vec Byte (suc n)) → head p ≡ lookup p F.zero
  head-lookup (x ∷ xs) = refl
lookup-mix {w} {n = suc n} ps a (F.suc j) = trans (lookup-mix (λ i → tail (ps i)) a j)
  (sum-cong w _ _ (λ i → cong (a i ⊗_) (tail-lookup (ps i) j)))
  where
  tail-lookup : ∀ {n} (p : Vec Byte (suc n)) (j : Fin n) → lookup (tail p) j ≡ lookup p (F.suc j)
  tail-lookup (x ∷ xs) j = refl

module Cardinal {n : ℕ} (xs : Vec Byte n) (units : Newton.Units xs) where
  cardinal : Fin n → Vec Byte n
  cardinal i = Newton.interpolate xs units (delta i)

  -- A polynomial is the linear combination of cardinal polynomials at its values.
  at-nodes : (p : Vec Byte n) (j : Fin n) →
    RS.eval (mix n cardinal (λ i → RS.eval p (lookup xs i))) (lookup xs j) ≡ RS.eval p (lookup xs j)
  at-nodes p j = trans (eval-mix n cardinal (λ i → RS.eval p (lookup xs i)) (lookup xs j))
    (trans (sum-cong n _ _ (λ i → trans (cong (RS.eval p (lookup xs i) ⊗_) (Newton.at-nodes xs units (delta i) j))
      (trans (R.*-comm (RS.eval p (lookup xs i)) (delta i j)) (cong (_⊗ RS.eval p (lookup xs i)) (delta-sym i j)))))
      (select n j (λ i → RS.eval p (lookup xs i))))

  coefficient : (p : Vec Byte n) (j : Fin n) →
    lookup (mix n cardinal (λ i → RS.eval p (lookup xs i))) j ≡ lookup p j
  coefficient p j = trans (sym (Newton.recover xs units (λ i → RS.eval p (lookup xs i)) (mix n cardinal (λ i → RS.eval p (lookup xs i))) (λ i → sym (at-nodes p i)) j))
    (Newton.recover xs units (λ i → RS.eval p (lookup xs i)) p (λ _ → refl) j)

  -- Every coefficient is a weighted sum of the values at the nodes.
  coefficient-sum : (p : Vec Byte n) (j : Fin n) →
    sum n (λ i → RS.eval p (lookup xs i) ⊗ lookup (cardinal i) j) ≡ lookup p j
  coefficient-sum p j = trans (sym (lookup-mix cardinal (λ i → RS.eval p (lookup xs i)) j)) (coefficient p j)

-- Monomials represented by coefficient vectors.
monomial : ∀ {n} → Fin n → Vec Byte n
monomial {suc n} F.zero = 1𝔽 ∷ Data.Vec.Base.replicate n 0𝔽
monomial (F.suc i) = 0𝔽 ∷ monomial i

private
  zeros-eval : ∀ n x → RS.eval (Data.Vec.Base.replicate n 0𝔽) x ≡ 0𝔽
  zeros-eval zero x = refl
  zeros-eval (suc n) x rewrite zeros-eval n x | R.zeroʳ x = refl

open import HQC.Moments using (_^_)

monomial-eval : ∀ {n} (i : Fin n) x → RS.eval (monomial i) x ≡ x ^ F.toℕ i
monomial-eval {suc n} F.zero x rewrite zeros-eval n x | R.zeroʳ x | R.+-identityʳ 1𝔽 = refl
monomial-eval (F.suc i) x rewrite monomial-eval i x | R.+-identityˡ (x ⊗ (x ^ F.toℕ i)) = refl

monomial-low-last : ∀ {n} (i : Fin n) → lookup (monomial (F.inject₁ i)) (F.fromℕ n) ≡ 0𝔽
monomial-low-last {suc n} F.zero = Data.Vec.Properties.lookup-replicate (F.fromℕ n) 0𝔽
monomial-low-last {suc n} (F.suc i) = monomial-low-last i

monomial-top-last : ∀ n → lookup (monomial (F.fromℕ n)) (F.fromℕ n) ≡ 1𝔽
monomial-top-last zero = refl
monomial-top-last (suc n) = monomial-top-last n

module Leading {t : ℕ} (xs : Vec Byte (suc t)) (units : Newton.Units xs) where
  module C = Cardinal xs units
  weight : Fin (suc t) → Byte
  weight i = lookup (C.cardinal i) (F.fromℕ t)

  lower : (k : Fin t) → sum (suc t) (λ i → (lookup xs i ^ F.toℕ k) ⊗ weight i) ≡ 0𝔽
  lower k = trans (sum-cong (suc t) _ _ (λ i → cong (_⊗ weight i)
    (sym (trans (monomial-eval (F.inject₁ k) (lookup xs i))
      (cong (lookup xs i ^_) (Data.Fin.Properties.toℕ-inject₁ k))))))
    (trans (C.coefficient-sum (monomial (F.inject₁ k)) (F.fromℕ t)) (monomial-low-last k))

  top : sum (suc t) (λ i → (lookup xs i ^ t) ⊗ weight i) ≡ 1𝔽
  top = trans (sum-cong (suc t) _ _ (λ i → cong (_⊗ weight i)
    (sym (trans (monomial-eval (F.fromℕ t) (lookup xs i))
      (cong (lookup xs i ^_) (Data.Fin.Properties.toℕ-fromℕ t))))))
    (trans (C.coefficient-sum (monomial (F.fromℕ t)) (F.fromℕ t)) (monomial-top-last t))
