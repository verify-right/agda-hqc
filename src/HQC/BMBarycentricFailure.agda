{-# OPTIONS --safe --without-K #-}
-- Connect the explicit recurrence to the executable finite decoder.
module HQC.BMBarycentricFailure where

open import HQC.Byte
open import HQC.Field using (Distinct)
import HQC.BMBarycentric as B
import HQC.BMFiniteFailure as Failure
open import HQC.BMRegisters using (Beyond; pair; pair-vec)
open import HQC.PolynomialAction using (at)
open import HQC.Evaluator using (checks)
import HQC.TruncatedSeries
import HQC.BMSyndromeNonzero
import Data.Fin.Base
import Data.Empty
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; s≤s)
import Data.Nat.Properties as N
open import Data.Vec.Base using (Vec; []; _∷_; head)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)

private
  beyond : ∀ {n} (p : Vec Byte n) → Beyond n (at p)
  beyond [] j h = refl
  beyond (a ∷ p) (suc j) (s≤s h) = beyond p j h

  at-head : ∀ {n} (p : Vec Byte (suc n)) → at p zero ≡ head p
  at-head (a ∷ p) = refl

module Case {t : ℕ} (xs es : Vec Byte (suc t)) (distinct : Distinct xs)
  (nonzero : ∀ i → Data.Vec.Base.lookup xs i ≢ 0𝔽)
  (active : ∀ i → Data.Vec.Base.lookup es i ≢ 0𝔽) where
  module C = B.Construction xs es distinct nonzero active

  module Sufficient (nz : C.D ≢ 0𝔽) where
    private
      p = C.causal nz
      rows : ∀ j → t ≤ j → j < t + t → pair (at p) (checks xs es) j ≡ 0𝔽
      rows j lo hi = trans (sym (pair-vec p (checks xs es) j))
        (subst (λ z → HQC.TruncatedSeries.conv p (checks xs es) z ≡ 0𝔽)
          (trans (N.+-comm t (j ∸ t)) (N.m∸n+n≡m lo))
          (C.causal-recurrence nz (j ∸ t)
            (subst ((j ∸ t) <_) (N.m+n∸m≡n t t) (N.∸-monoˡ-< hi lo))))
      norm : at p zero ≡ 1𝔽
      norm = trans (at-head p) (C.causal-normalized nz)

    module Result = Failure.Case t xs es distinct nonzero active (at p) (beyond p) norm rows
    open Result public using (unchanged; repair-unchanged; repair-fails)

  -- A window containing at least t+1 syndromes cannot be entirely zero.
  nonzero-window : suc t ≤ t + t → (i : Data.Fin.Base.Fin (suc t)) →
    (∀ j → j < t + t → checks xs es j ≡ 0𝔽) → Data.Empty.⊥
  nonzero-window enough i allzero = HQC.BMSyndromeNonzero.nonzero-syndrome
    xs es distinct nonzero i (active i) (λ j lt → allzero j (N.≤-trans lt enough))
