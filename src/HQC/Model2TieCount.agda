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
open import Probability.FixedWeight using (Vector; weight; common; vectors; count; count-cong; total; total-cong; upto)
open import Probability.IncidenceSelection using (count-mono)
import Coding.ChungErdos as CE
import HQC.ReedMuller as RM
import HQC.ReedMullerVectors as V
import HQC.ReedMullerUnflatten as U
import HQC.MaximumLikelihood as ML
import HQC.Model2RivalWitness as Witness
import HQC.ReedMullerShellHistogram
import Probability.PairOverlap as Pair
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

  qualifies : Competitor → ℕ → Bool
  qualifies c j = if priority c then 32 * r ≤ᵇ j else 32 * r <ᵇ j

  hit : Vector (V.len 7 r) → Competitor → Bool
  hit e c = (weight e ≡ᵇ shell) ∧ qualifies c (overlap-count e c)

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

  -- Exact two-rival count, retaining each rival's independent tie priority.
  -- The four region sizes also handle equal or complementary supports.
  pair-count : ∀ c d → count (λ e → hit e c ∧ hit e d) (vectors (V.len 7 r)) ≡
    let A = V.codeword r (symbol c); B = V.codeword r (symbol d)
        module R = Pair.Regions A B
        G = λ x y → qualifies c x ∧ qualifies d y
    in upto (λ i → upto (λ j → upto (λ k → Pair.term A B shell G i j k) R.s₂) R.s₁) R.s₀
  pair-count c d = trans (count-cong (λ e → rearrange (weight e ≡ᵇ shell)
    (qualifies c (overlap-count e c)) (qualifies d (overlap-count e d))) (vectors (V.len 7 r)))
    (Pair.pair-law (V.codeword r (symbol c)) (V.codeword r (symbol d)) shell
      (λ x y → qualifies c x ∧ qualifies d y))
    where
    rearrange : ∀ a b c → (a ∧ b) ∧ (a ∧ c) ≡ a ∧ (b ∧ c)
    rearrange false b c = refl
    rearrange true b c = refl

  pair-value : Competitor → Competitor → ℕ
  pair-value c d = let A = V.codeword r (symbol c); B = V.codeword r (symbol d)
                       module R = Pair.Regions A B
                       G = λ x y → qualifies c x ∧ qualifies d y
                   in upto (λ i → upto (λ j → upto (λ k → Pair.term A B shell G i j k) R.s₂) R.s₁) R.s₀

  -- Q counts ordered pairs, including the diagonal, exactly as required by
  -- the checked Dawson–Sankoff inequality above.
  Q-exact : Events.Q ≡ total (λ c → total (pair-value c) competitors) competitors
  Q-exact = trans Events.Q-pairs (total-cong (λ c → total-cong (pair-count c) competitors) competitors)

  -- A supplied integer lower certificate avoids division in the theorem.
  -- The factor is positive because the parameter is suc ρ.
  lower-numerator : ∀ ρ → (2 * ρ * Events.S + Events.S) Data.Nat.Base.∸ Events.Q ≤
    ρ * suc ρ * count wrong (vectors (V.len 7 r))
  lower-numerator ρ = N.m≤n+o⇒m∸n≤o (2 * ρ * Events.S + Events.S) Events.Q
    (subst (λ z → 2 * ρ * Events.S + Events.S ≤ z)
      (N.+-comm (ρ * suc ρ * count wrong (vectors (V.len 7 r))) Events.Q)
      (dawson-sankoff ρ))

  certified-lower : ∀ ρ L → L * (suc ρ * suc (suc ρ)) ≤
    (2 * suc ρ * Events.S + Events.S) Data.Nat.Base.∸ Events.Q →
    L ≤ count wrong (vectors (V.len 7 r))
  certified-lower ρ L cert = N.*-cancelʳ-≤ L (count wrong (vectors (V.len 7 r)))
    (suc ρ * suc (suc ρ))
    (N.≤-trans cert
      (N.≤-trans (lower-numerator (suc ρ))
        (N.≤-reflexive (N.*-comm (suc ρ * suc (suc ρ)) (count wrong (vectors (V.len 7 r)))))))

  -- A lower bound for S and upper bound for Q can be certified separately.
  -- This keeps large externally computed integer enclosures out of proof
  -- reduction while retaining exact, one-sided arithmetic.
  certified-interval : ∀ ρ L Slo Qhi → Slo ≤ Events.S → Events.Q ≤ Qhi →
    L * (suc ρ * suc (suc ρ)) ≤ (2 * suc ρ * Slo + Slo) Data.Nat.Base.∸ Qhi →
    L ≤ count wrong (vectors (V.len 7 r))
  certified-interval ρ L Slo Qhi s-bound q-bound cert = certified-lower ρ L
    (N.≤-trans cert (N.∸-mono
      (N.+-mono-≤ (N.*-monoʳ-≤ (2 * suc ρ) s-bound) s-bound) q-bound))

  check-lower : ℕ → ℕ → ℕ → ℕ → Bool
  check-lower ρ L Slo Qhi = L * (suc ρ * suc (suc ρ)) ≤ᵇ
    ((2 * suc ρ * Slo + Slo) Data.Nat.Base.∸ Qhi)

  check-lower-sound : ∀ ρ L Slo Qhi → Slo ≤ Events.S → Events.Q ≤ Qhi →
    check-lower ρ L Slo Qhi ≡ true → L ≤ count wrong (vectors (V.len 7 r))
  check-lower-sound ρ L Slo Qhi s-bound q-bound checked =
    certified-interval ρ L Slo Qhi s-bound q-bound
      (N.≤ᵇ⇒≤ _ _ (subst T (sym checked) tt))

  -- A complete local checker: the two enclosure checks refer to the exact
  -- finite single and ordered-pair sums, not estimated moments.
  S-value : ℕ
  S-value = total (λ c → if priority c then HQC.ReedMullerShellHistogram.balanced r shell (32 * r)
    else HQC.ReedMullerShellHistogram.balanced r shell (suc (32 * r))) competitors

  Q-value : ℕ
  Q-value = total (λ c → total (pair-value c) competitors) competitors

  check-moments : ℕ → ℕ → ℕ → ℕ → Bool
  check-moments ρ L Slo Qhi = (Slo ≤ᵇ S-value) ∧ ((Q-value ≤ᵇ Qhi) ∧ check-lower ρ L Slo Qhi)

  check-moments-sound : ∀ ρ L Slo Qhi → check-moments ρ L Slo Qhi ≡ true →
    L ≤ count wrong (vectors (V.len 7 r))
  check-moments-sound ρ L Slo Qhi checked = check-lower-sound ρ L Slo Qhi
    (subst (Slo ≤_) (sym S-exact)
      (N.≤ᵇ⇒≤ Slo S-value (subst T (sym (left {a = Slo ≤ᵇ S-value} {b = (Q-value ≤ᵇ Qhi) ∧ check-lower ρ L Slo Qhi} checked)) tt)))
    (subst (_≤ Qhi) (sym Q-exact)
      (N.≤ᵇ⇒≤ Q-value Qhi (subst T (sym (left {a = Q-value ≤ᵇ Qhi} {b = check-lower ρ L Slo Qhi} (right {a = Slo ≤ᵇ S-value} {b = (Q-value ≤ᵇ Qhi) ∧ check-lower ρ L Slo Qhi} checked))) tt)))
    (right {a = Q-value ≤ᵇ Qhi} {b = check-lower ρ L Slo Qhi}
      (right {a = Slo ≤ᵇ S-value} {b = (Q-value ≤ᵇ Qhi) ∧ check-lower ρ L Slo Qhi} checked))
