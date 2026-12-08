{-# OPTIONS --safe --without-K #-}
-- Tie-aware rival events give a constructive wrong-output lower bound.
module HQC.Model2TieCount where

open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _≤_; _≤ᵇ_; _<ᵇ_; _≡ᵇ_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; false; T; not; _∧_; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.List.Base using (List; []; _∷_)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Probability.FixedWeight using (Vector; weight; common; vectors; count)
open import Probability.IncidenceSelection using (count-mono)
import Coding.ChungErdos as CE
import HQC.ReedMuller as RM
import HQC.ReedMullerVectors as V
import HQC.ReedMullerUnflatten as U
import HQC.MaximumLikelihood as ML
import HQC.Model2RivalWitness as Witness
import HQC.ReedMullerShellHistogram
open import HQC.ReedMullerFailure using (Competitor; symbol; competitors)
open import HQC.TieFairness using (_⊞_; _⊕ˢ_)

module Bound (r shell : ℕ) (sent : RM.Symbol 7) where
  block = U.block {d = 7} {r = r}
  received : Vector (V.len 7 r) → RM.Block 7 r
  received e = block e ⊞ RM.encode r sent
  other : Competitor → RM.Symbol 7
  other c = symbol c ⊕ˢ sent
  priority : Competitor → Bool
  priority c = RM.before (other c) sent
  overlap-count : Vector (V.len 7 r) → Competitor → ℕ
  overlap-count e c = common (V.codeword r (symbol c)) e

  hit : Vector (V.len 7 r) → Competitor → Bool
  hit e c = (weight e ≡ᵇ shell) ∧
    (if priority c then 32 * r ≤ᵇ overlap-count e c else 32 * r <ᵇ overlap-count e c)

  wrong : Vector (V.len 7 r) → Bool
  wrong e = (weight e ≡ᵇ shell) ∧ not (does (RM.decode (received e) ML.≟ sent))

  module Events = CE.Events hit competitors (vectors (V.len 7 r))

  private
    left : ∀ {a b : Bool} → a ∧ b ≡ true → a ≡ true
    left {true} {true} _ = refl
    right : ∀ {a b : Bool} → a ∧ b ≡ true → b ≡ true
    right {true} {true} _ = refl
    combine : ∀ {a b : Bool} → a ≡ true → b ≡ true → a ∧ b ≡ true
    combine refl refl = refl

    hit-wrong : ∀ e c → hit e c ≡ true → wrong e ≡ true
    hit-wrong e c yes-hit = combine (left yes-hit) fail
      where
      module R = Witness.Witness r sent c
      contradict : RM.decode (received e) ≡ sent → Data.Empty.⊥
      contradict eq with priority c in choice
      ... | true = R.earlier choice e
        (N.≤ᵇ⇒≤ (32 * r) (overlap-count e c) (subst T (sym (right yes-hit)) tt)) eq
      ... | false = R.strict e
        (N.<ᵇ⇒< (32 * r) (overlap-count e c) (subst T (sym (right yes-hit)) tt)) eq
      fail : not (does (RM.decode (received e) ML.≟ sent)) ≡ true
      fail with RM.decode (received e) ML.≟ sent
      ... | yes eq = ⊥-elim (contradict eq)
      ... | no _ = refl

    any-wrong : ∀ e (cs : List Competitor) → any (hit e) cs ≡ true → wrong e ≡ true
    any-wrong e [] ()
    any-wrong e (c ∷ cs) ok with hit e c in test
    ... | true = hit-wrong e c test
    ... | false = any-wrong e cs ok

  union≤wrong : Events.Fb ≤ count wrong (vectors (V.len 7 r))
  union≤wrong = count-mono Events.beaten wrong (vectors (V.len 7 r)) (λ e → any-wrong e competitors)

  -- Exact S and Q are still to be expressed using the tie-aware pair counts.
  dawson-sankoff : ∀ ρ → 2 * ρ * Events.S + Events.S ≤
    ρ * suc ρ * count wrong (vectors (V.len 7 r)) + Events.Q
  dawson-sankoff ρ = N.≤-trans (Events.events-dawson-sankoff ρ)
    (N.+-monoˡ-≤ Events.Q (N.*-monoʳ-≤ (ρ * suc ρ) union≤wrong))

  -- A priority tie uses the weak threshold; other rivals use a strict one.
  single-count : ∀ c → count (λ e → hit e c) (vectors (V.len 7 r)) ≡
    (if priority c then HQC.ReedMullerShellHistogram.balanced r shell (32 * r)
      else HQC.ReedMullerShellHistogram.balanced r shell (suc (32 * r)))
  single-count c with priority c
  ... | true = trans (Probability.FixedWeight.overlap-law (V.codeword r (symbol c)) shell (λ j → 32 * r ≤ᵇ j))
    (HQC.ReedMullerShellHistogram.competitor-histogram r shell (32 * r) c)
  ... | false = trans (Probability.FixedWeight.overlap-law (V.codeword r (symbol c)) shell (λ j → suc (32 * r) ≤ᵇ j))
    (HQC.ReedMullerShellHistogram.competitor-histogram r shell (suc (32 * r)) c)

  -- Exact first moment, retaining the actual priority of every rival.
  S-exact : Events.S ≡ Probability.FixedWeight.total (λ c →
    if priority c then HQC.ReedMullerShellHistogram.balanced r shell (32 * r)
      else HQC.ReedMullerShellHistogram.balanced r shell (suc (32 * r))) competitors
  S-exact = trans Events.S-singles (Probability.FixedWeight.total-cong single-count competitors)
