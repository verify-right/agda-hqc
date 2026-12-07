{-# OPTIONS --safe --without-K #-}
-- Pointwise shell-cap envelope for a union of balanced rivals and one
-- all-ones rival. This statement makes no distributional assumption.
module HQC.ShellCapMajorant where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _≤ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Fin.Base as F using (Fin)
open import Data.Bool.Base using (Bool; true; false; T; if_then_else_)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
import Probability.FactorialMoments N.+-*-commutativeSemiring as FM
import Probability.Weights N.+-*-commutativeSemiring as W

-- A true entry contributes at least one to the finite Boolean count.
count-hit : ∀ {m} (hits : Fin m → Bool) (i : Fin m) → hits i ≡ true → 1 ≤ FM.count hits
count-hit {suc m} hits F.zero h rewrite h = s≤s z≤n
count-hit {suc m} hits (F.suc i) h with hits F.zero
... | false = count-hit (λ j → hits (F.suc j)) i h
... | true = N.m≤n⇒m≤1+n (count-hit (λ j → hits (F.suc j)) i h)

-- The high branch is one; below the cutoff count qualifying rivals.
majorant : ∀ {m} → ℕ → ℕ → (Fin m → Bool) → ℕ
majorant cutoff weight hits = if cutoff ≤ᵇ weight then 1 else FM.count hits

-- The event must be witnessed either by the all-ones rival (whose overlap
-- forces weight ≥ H), or by one of the explicitly counted balanced rivals.
pointwise : ∀ {m} (cutoff H weight : ℕ) (hits : Fin m → Bool) (event : Bool) →
  cutoff ≤ H →
  (event ≡ true → (H ≤ weight) ⊎ Σ (Fin m) (λ i → hits i ≡ true)) →
  W.indicator event ≤ majorant cutoff weight hits
pointwise cutoff H weight hits false cutoff≤H coverage = z≤n
pointwise cutoff H weight hits true cutoff≤H coverage with cutoff ≤ᵇ weight in high
... | true = N.≤-refl
... | false with coverage refl
...   | inj₁ H≤weight = ⊥-elim (subst T high (N.≤⇒≤ᵇ (N.≤-trans cutoff≤H H≤weight)))
...   | inj₂ (i , hit) = count-hit hits i hit

open import Data.Bool.Base using (_∨_)

any-hit : ∀ {m} → (Fin m → Bool) → Bool
any-hit {zero} hits = false
any-hit {suc m} hits = hits F.zero ∨ any-hit (λ i → hits (F.suc i))

private
  witness : ∀ {m} (hits : Fin m → Bool) → any-hit hits ≡ true → Σ (Fin m) (λ i → hits i ≡ true)
  witness {suc m} hits proof with hits F.zero in first
  ... | true = F.zero , first
  ... | false with witness (λ i → hits (F.suc i)) proof
  ...   | i , hit = F.suc i , hit

-- The actual union event expressed by one all-ones threshold and the
-- balanced rival tests. The low-shell threshold is encoded in hits.
qualifies : ∀ {m} → ℕ → ℕ → (Fin m → Bool) → Bool
qualifies H weight hits = (H ≤ᵇ weight) ∨ any-hit hits

qualifies-bound : ∀ {m} cutoff H weight (hits : Fin m → Bool) → cutoff ≤ H →
  W.indicator (qualifies H weight hits) ≤ majorant cutoff weight hits
qualifies-bound cutoff H weight hits cutoff≤H = pointwise cutoff H weight hits (qualifies H weight hits) cutoff≤H coverage
  where
  coverage : qualifies H weight hits ≡ true → (H ≤ weight) ⊎ Σ (Fin _) (λ i → hits i ≡ true)
  coverage proof with H ≤ᵇ weight in all
  ... | true = inj₁ (N.≤ᵇ⇒≤ H weight (subst T (sym all) tt))
  ... | false = inj₂ (witness hits proof)
