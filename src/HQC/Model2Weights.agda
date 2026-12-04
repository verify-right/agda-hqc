{-# OPTIONS --safe --without-K #-}
-- The weight law of one parity word of Model 2 (Bitzer et al., ePrint
-- 2025/2259, Eq. (5); HQC specification v5.1, Eq. (8)) as a coefficient.
--
-- Model 2 takes n independent coordinates L₁, …, L_n with Pr(Lᵢ = j) ∝ h(j)
-- (`HQC.Model2.h`), conditions on Σ Lᵢ = s, and keeps the parities. Split
-- H(z) = Σ_j h(j) z^j into even and odd parts E(z) and O(z). Then
--   Σ_{L : Σ Lᵢ = s, #{i : Lᵢ odd} = m} Πᵢ h(Lᵢ) = [z^s u^m] (E(z) + u·O(z))ⁿ   (`weight-law`).
-- This is `Coding.BlockFailure.block-shells` with each coordinate a block
-- whose points are the values j, sized by j, and an odd value counted as a
-- "failure". By the binomial theorem in R[z], the right side equals
-- C(n, m)·[z^s] E(z)^{n−m} O(z)^m, the numerator of Eq. (8); summing over m
-- gives the denominator [z^s] H(z)ⁿ. That last step is not formalized.
open import Data.Nat.Base using (ℕ)
module HQC.Model2Weights (n a b : ℕ) where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _⊓_; _≡ᵇ_)
open import Data.Nat.Properties as NP using (+-*-commutativeSemiring)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.List.Base using (List; []; _∷_; upTo; replicate)
open import Data.Product.Base using (_,_)
import Data.Unit.Polymorphic as U
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (odd)
open import Coding.BlockFailure +-*-commutativeSemiring
open import Probability.FailureCount +-*-commutativeSemiring using (Outcome; exactly)
import HQC.Model2 n a b as M

-- One coordinate: the values 0, …, a ⊓ b, sized by themselves.
coordinate : Block
coordinate = record { Point = ℕ ; points = upTo (suc (a ⊓ b)) ; size = λ j → j }

coordinates : ℕ → List Block
coordinates k = replicate k coordinate

-- An even value "succeeds" and an odd one "fails", each with mass h.
parity : ℕ → Outcome
parity j = if odd j then (0 , M.h j) else (M.h j , 0)

decoders : ∀ k → Decoders (coordinates k)
decoders zero = U.tt
decoders (suc k) = parity , decoders k

-- Πᵢ h(Lᵢ) and #{i : Lᵢ odd}.
mass : ∀ {k} → Tuple (coordinates k) → ℕ
mass {zero} _ = 1
mass {suc k} (j , v) = M.h j * mass v

odds : ∀ {k} → Tuple (coordinates k) → ℕ
odds {zero} _ = 0
odds {suc k} (j , v) = (if odd j then 1 else 0) + odds v

private
  lift : ∀ (y : ℕ) c {x : ℕ} → y * (if c then x else 0) ≡ (if c then y * x else 0)
  lift y true = refl
  lift y false = NP.*-zeroʳ y

  -- With deterministic parities, exactly m failures has weight [odds = m]·mass.
  exactly-parity : ∀ k (v : Tuple (coordinates k)) m →
    exactly (outcomes {coordinates k} (decoders k) v) m ≡ (if odds v ≡ᵇ m then mass v else 0)
  exactly-parity zero v zero = refl
  exactly-parity zero v (suc m) = refl
  exactly-parity (suc k) (j , v) m with odd j | m
  ... | false | zero = trans (cong (M.h j *_) (exactly-parity k v 0)) (lift (M.h j) (odds v ≡ᵇ 0))
  ... | false | suc m′ = trans (NP.+-identityʳ _) (trans (cong (M.h j *_) (exactly-parity k v (suc m′))) (lift (M.h j) (odds v ≡ᵇ suc m′)))
  ... | true | zero = refl
  ... | true | suc m′ = trans (cong (M.h j *_) (exactly-parity k v m′)) (lift (M.h j) (odds v ≡ᵇ m′))

  select : ∀ c (x : ℕ) → (if c then 1 else 0) * x ≡ (if c then x else 0)
  select true x = NP.+-identityʳ x
  select false x = refl

  split : ∀ c d (x : ℕ) → (if c then (if d then x else 0) else 0) ≡ (if c ∧ d then x else 0)
  split true d x = refl
  split false d x = refl

-- Σ_{L : Σ Lᵢ = s, odds L = m} Πᵢ h(Lᵢ) = [z^s u^m] (E + u·O)ⁿ.
weight-law : ∀ s m →
  total (λ v → if (tweight {coordinates n} v ≡ᵇ s) ∧ (odds v ≡ᵇ m) then mass v else 0) (tuples (coordinates n))
    ≡ shells (coordinates n) (decoders n) s m
weight-law s m = trans (total-cong′ (tuples (coordinates n))) (block-shells (coordinates n) (decoders n) s m)
  where
  point : ∀ v → (if (tweight {coordinates n} v ≡ᵇ s) ∧ (odds v ≡ᵇ m) then mass v else 0)
              ≡ (if tweight {coordinates n} v ≡ᵇ s then 1 else 0) * exactly (outcomes {coordinates n} (decoders n) v) m
  point v = trans (sym (split (tweight {coordinates n} v ≡ᵇ s) (odds v ≡ᵇ m) (mass v)))
    (trans (cong (λ x → if tweight {coordinates n} v ≡ᵇ s then x else 0) (sym (exactly-parity n v m)))
      (sym (select (tweight {coordinates n} v ≡ᵇ s) _)))
  total-cong′ : ∀ vs → total (λ v → if (tweight {coordinates n} v ≡ᵇ s) ∧ (odds v ≡ᵇ m) then mass v else 0) vs
                     ≡ total (λ v → (if tweight {coordinates n} v ≡ᵇ s then 1 else 0) * exactly (outcomes {coordinates n} (decoders n) v) m) vs
  total-cong′ [] = refl
  total-cong′ (v ∷ vs) = cong₂ _+_ (point v) (total-cong′ vs)
