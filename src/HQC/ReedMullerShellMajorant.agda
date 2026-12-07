{-# OPTIONS --safe --without-K #-}
-- Pointwise shell-cap envelope for the 254 balanced RM competitors.
module HQC.ReedMullerShellMajorant where

open import Data.Nat.Base using (ℕ; _≤_; _≤ᵇ_)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (length)
open import Data.Vec.Base using (fromList; lookup)
open import Data.Bool.Base using (Bool)
import Data.Nat.Properties as N
import Probability.Weights N.+-*-commutativeSemiring as W
open import Probability.FixedWeight using (Vector; weight; common)
open import HQC.ReedMullerVectors using (len; codeword)
open import HQC.ReedMullerFailure using (competitors; symbol)
import HQC.ShellCapMajorant as Shell

balanced-hit : ∀ r h → Vector (len 7 r) → Fin (length competitors) → Bool
balanced-hit r h e i = h ≤ᵇ common (codeword r (symbol (lookup (fromList competitors) i))) e

-- The all-ones rival qualifies at block weight H; the balanced rivals
-- qualify at their common overlap h.
event : ∀ r h H → Vector (len 7 r) → Bool
event r h H e = Shell.qualifies H (weight e) (balanced-hit r h e)

proxy : ∀ r h cutoff → Vector (len 7 r) → ℕ
proxy r h cutoff e = Shell.majorant cutoff (weight e) (balanced-hit r h e)

pointwise : ∀ r h H cutoff e → cutoff ≤ H → W.indicator (event r h H e) ≤ proxy r h cutoff e
pointwise r h H cutoff e le = Shell.qualifies-bound cutoff H (weight e) (balanced-hit r h e) le

open import Data.Nat.Base using (suc; _+_; _*_; _<ᵇ_)
open import Data.Bool.Base using (true; _∧_)
open import Probability.FixedWeight using (choose)
import Probability.FactorialMoments N.+-*-commutativeSemiring as FM
import HQC.JointCostMoments as Joint

-- Composes the explicit RM rival events with the gated two-cost bound,
-- for any finite weighted noise law.
cost-bound : ∀ {n m} (w : W.Weights n) r
  (noise : Fin m → Fin n → Vector (len 7 r)) (G : Fin n → Bool)
  hA HA sA hB HB sB t k → sA ≤ HA → sB ≤ HB →
  FM.ofℕ (choose (suc t) k) * W.Pr w (λ ω → G ω ∧ (t <ᵇ
    (FM.count (λ i → event r hA HA (noise i ω)) + FM.count (λ i → event r hB HB (noise i ω))))) ≤
  W.E w (λ ω → W.indicator (G ω) * FM.elementary k (Joint.append
    (λ i → proxy r hA sA (noise i ω)) (λ i → proxy r hB sB (noise i ω))))
cost-bound w r noise G hA HA sA hB HB sB t k a b =
  Joint.gated-majorant-bound w (λ i ω → event r hA HA (noise i ω))
    (λ i ω → event r hB HB (noise i ω)) G
    (λ i ω → proxy r hA sA (noise i ω)) (λ i ω → proxy r hB sB (noise i ω)) t k
    (λ i ω → pointwise r hA HA sA (noise i ω) a)
    (λ i ω → pointwise r hB HB sB (noise i ω) b)

open import Probability.Counting using (ordered; nonneg)
open import Probability.Order N.+-*-commutativeSemiring using (module Properties)
open import Relation.Binary.PropositionalEquality using (sym)
module P = Properties ordered

hard-bound : ∀ {n m} (w : W.Weights n) r
  (noise : Fin m → Fin n → Vector (len 7 r)) (G : Fin n → Bool) h H cutoff k → cutoff ≤ H →
  FM.conjunction-sum w k (λ i ω → event r h H (noise i ω)) G ≤
  W.E w (λ ω → W.indicator (G ω) * FM.elementary k (λ i → proxy r h cutoff (noise i ω)))
hard-bound {n} {m} w r noise G h H cutoff k le = N.≤-trans
  (N.≤-reflexive (sym (FM.conjunction-sum-expectation {n} {J = m} w k (λ i ω → event r h H (noise i ω)) G)))
  (P.E-mono {w = w} (nonneg w) (λ ω → N.*-monoʳ-≤ (W.indicator (G ω))
    (Joint.elementary-mono k _ _ (λ i → pointwise r h H cutoff (noise i ω) le))))
