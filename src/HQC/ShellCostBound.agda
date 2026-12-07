{-# OPTIONS --safe --without-K #-}
-- Compose pointwise shell envelopes with the gated factorial bound.
module HQC.ShellCostBound where

open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _≤_; _<ᵇ_)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool; true; _∧_)
open import Data.Sum.Base using (_⊎_)
open import Data.Product.Base using (Σ)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Probability.FixedWeight using (choose)
import Probability.FactorialMoments N.+-*-commutativeSemiring as FM
import Probability.Weights N.+-*-commutativeSemiring as W
import HQC.ShellCapMajorant as Shell
import HQC.JointCostMoments as Joint

-- The hypotheses describe the rival classification. They are pointwise:
-- no conditional-shell uniformity or coordinate independence is assumed.
bound : ∀ {n m r} (w : W.Weights n)
  (A B : Fin m → Fin n → Bool) (G : Fin n → Bool)
  (weight : Fin m → Fin n → ℕ)
  (hitsA hitsB : Fin m → Fin n → Fin r → Bool)
  (cutA allA cutB allB t k : ℕ) →
  cutA ≤ allA → cutB ≤ allB →
  (∀ i ω → A i ω ≡ true → (allA ≤ weight i ω) ⊎ Σ (Fin r) (λ c → hitsA i ω c ≡ true)) →
  (∀ i ω → B i ω ≡ true → (allB ≤ weight i ω) ⊎ Σ (Fin r) (λ c → hitsB i ω c ≡ true)) →
  FM.ofℕ (choose (suc t) k) * W.Pr w (λ ω → G ω ∧ (t <ᵇ (FM.count (λ i → A i ω) + FM.count (λ i → B i ω)))) ≤
  W.E w (λ ω → W.indicator (G ω) * FM.elementary k (Joint.append
    (λ i → Shell.majorant cutA (weight i ω) (hitsA i ω))
    (λ i → Shell.majorant cutB (weight i ω) (hitsB i ω))))
bound w A B G weight hitsA hitsB cutA allA cutB allB t k ca cb coverA coverB =
  Joint.gated-majorant-bound w A B G
    (λ i ω → Shell.majorant cutA (weight i ω) (hitsA i ω))
    (λ i ω → Shell.majorant cutB (weight i ω) (hitsB i ω)) t k
    (λ i ω → Shell.pointwise cutA allA (weight i ω) (hitsA i ω) (A i ω) ca (coverA i ω))
    (λ i ω → Shell.pointwise cutB allB (weight i ω) (hitsB i ω) (B i ω) cb (coverB i ω))

open import Relation.Binary.PropositionalEquality using (sym)
open import Probability.Counting using (ordered; nonneg)
open import Probability.Order N.+-*-commutativeSemiring using (module Properties)
module P = Properties ordered

-- The hard-decision outer factorial sum is bounded by the same pointwise
-- shell majorants, retaining the gate and the actual joint law.
hard-bound : ∀ {n m r} (w : W.Weights n)
  (A : Fin m → Fin n → Bool) (G : Fin n → Bool)
  (weight : Fin m → Fin n → ℕ) (hits : Fin m → Fin n → Fin r → Bool)
  (cut all k : ℕ) → cut ≤ all →
  (∀ i ω → A i ω ≡ true → (all ≤ weight i ω) ⊎ Σ (Fin r) (λ c → hits i ω c ≡ true)) →
  FM.conjunction-sum w k A G ≤
  W.E w (λ ω → W.indicator (G ω) * FM.elementary k (λ i → Shell.majorant cut (weight i ω) (hits i ω)))
hard-bound {n} {m} w A G weight hits cut all k cut≤all cover = N.≤-trans
  (N.≤-reflexive (sym (FM.conjunction-sum-expectation {n} {J = m} w k A G)))
  (P.E-mono {w = w} (nonneg w) (λ ω → N.*-monoʳ-≤ (W.indicator (G ω))
    (Joint.elementary-mono k _ _ (λ i → Shell.pointwise cut all (weight i ω) (hits i ω) (A i ω) cut≤all (cover i ω)))))
