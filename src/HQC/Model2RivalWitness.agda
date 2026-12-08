{-# OPTIONS --safe --without-K #-}
-- Qualifying overlap events imply wrong RM decoding, including priority ties.
module HQC.Model2RivalWitness where

open import Data.Nat.Base using (ℕ; _+_; _*_; _≤_; _<_)
import Data.Nat.Properties as N
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (_xor_; _∧_)
import Data.Bool.Properties as BP
open import Data.List.Base using ([])
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst₂)
open import Probability.FixedWeight using (Vector; weight; common; weight-cong)
open import Probability.WordMoments using (xor-weight)
import HQC.ReedMuller as RM
import HQC.ReedMullerVectors as V
import HQC.ReedMullerUnflatten as U
import HQC.UnsafeOverlap as Overlap
import HQC.ReedMullerFailure as RF
import HQC.Model2TieWitness as TieWitness
open import HQC.ReedMullerFailure using (Competitor; symbol)
open import HQC.TieFairness using (_⊞_; _⊕ˢ_; 0ˢ; ⊕-cancel; ⊕-self; shift)

module Witness (r : ℕ) (sent : RM.Symbol 7) (rival : Competitor) where
  c = symbol rival
  support = V.codeword r c
  block = U.block {d = 7} {r = r}
  received : Vector (V.len 7 r) → RM.Block 7 r
  received e = block e ⊞ RM.encode r sent
  other : RM.Symbol 7
  other = c ⊕ˢ sent

  private
    distance-rival : ∀ e → RM.distance (block e) c ≡ weight (λ i → support i xor e i)
    distance-rival e = trans (Overlap.distance-vector-form (block e) c)
      (weight-cong (λ i → trans (cong (_xor support i) (U.flat {d = 7} {r = r} e i)) (BP.xor-comm (e i) (support i))))

    distance-zero : ∀ e → RM.distance (block e) 0ˢ ≡ weight e
    distance-zero e = trans (Overlap.distance-zero-form (block e)) (weight-cong (U.flat {d = 7} {r = r} e))

    weight-competitor : ∀ p → weight (V.codeword r (symbol p)) ≡ 64 * r
    weight-competitor ((s , nz) , bit) = V.non-constant-weight r s bit nz
    weight-support : weight support ≡ 64 * r
    weight-support = weight-competitor rival

    twice-general : ∀ n → 2 * (32 * n) ≡ 64 * n
    twice-general = solve-∀
    twice : 2 * (32 * r) ≡ 64 * r
    twice = twice-general r

    identity : ∀ e → weight (λ i → support i xor e i) + 2 * common support e ≡
      (2 * (32 * r)) + weight e
    identity e = trans (xor-weight support e) (cong (_+ weight e) (trans weight-support (sym twice)))

    weak-near : ∀ e → 32 * r ≤ common support e → RM.distance (block e) c ≤ RM.distance (block e) 0ˢ
    weak-near e h = subst₂ _≤_ (sym (distance-rival e)) (sym (distance-zero e))
      (N.+-cancelʳ-≤ (2 * common support e) _ _
        (N.≤-trans (N.≤-reflexive (identity e))
          (N.≤-trans (N.+-monoˡ-≤ (weight e) (N.*-monoʳ-≤ 2 h))
            (N.≤-reflexive (N.+-comm (2 * common support e) (weight e))))))

    rival-shift : ∀ e → RM.distance (received e) other ≡ RM.distance (block e) c
    rival-shift e = trans (shift (block e) sent other) (cong (RM.distance (block e)) (⊕-cancel c sent))
    sent-shift : ∀ e → RM.distance (received e) sent ≡ RM.distance (block e) 0ˢ
    sent-shift e = trans (shift (block e) sent sent) (cong (RM.distance (block e)) (⊕-self sent))

  strict : ∀ e → 32 * r < common support e → RM.decode (received e) ≢ sent
  strict e hit = TieWitness.strict-fails (received e) sent other
    (subst₂ _<_ (sym (rival-shift e)) (sym (sent-shift e))
      (subst₂ _<_ (sym (distance-rival e)) (sym (distance-zero e))
        (RF.Bounds.closer-fails r 0 [] rival e hit)))

  earlier : RM.before other sent ≡ Data.Bool.Base.true → ∀ e →
    32 * r ≤ common support e → RM.decode (received e) ≢ sent
  earlier priority e hit = TieWitness.earlier-fails (received e) sent other priority
    (subst₂ _≤_ (sym (rival-shift e)) (sym (sent-shift e)) (weak-near e hit))
