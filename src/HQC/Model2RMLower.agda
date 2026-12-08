{-# OPTIONS --safe --without-K #-}
-- Connect tie-aware RM moment certificates to byte-error shell counts.
module HQC.Model2RMLower where

open import Data.Nat.Base using (ℕ; suc; _*_; _≤_; _<_; _≡ᵇ_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; false; not; _∧_)
import Data.Bool.Properties as BP
open import Data.Vec.Base using (Vec; []; _∷_; replicate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (does)
open import Probability.FixedWeight using (weight; vectors; count; count-cong)
open import Probability.Characters using (count-filterᵇ)
import Probability.Finite as F
open import HQC.Byte using (Byte; 0𝔽; _⊕_)
import HQC.Byte as B
import HQC.Field as Field
import HQC.Concatenated as C
import HQC.MaximumLikelihood as ML
import HQC.Model2Symbol as Symbol
import HQC.Model2ByteFibre as ByteFibre
import HQC.Model2TieCount as Tie
import HQC.ReedMullerVectors as V

private
  xor-self : ∀ {n} (x : Vec Bool n) → x ⊕ x ≡ replicate n false
  xor-self [] = refl
  xor-self (x ∷ xs) = cong₂ _∷_ (BP.xor-same x) (xor-self xs)

module Bound (r shell : ℕ) (below : shell < 64 * r) (sent : Byte) where
  module W = ByteFibre.Wrong r shell below sent
  module T = Tie.Bound r shell (C.symbol sent)

  private
    zero-to-decoded : ∀ e → W.F.error e ≡ 0𝔽 → W.F.decoded e ≡ C.symbol sent
    zero-to-decoded e eq = trans (sym (Symbol.symbol-pack (W.F.decoded e)))
      (cong C.symbol (Field.xor-zero (C.pack (W.F.decoded e)) sent eq))

    decoded-to-zero : ∀ e → W.F.decoded e ≡ C.symbol sent → W.F.error e ≡ 0𝔽
    decoded-to-zero e eq = trans (cong (_⊕ sent)
      (trans (cong C.pack eq) (C.pack-symbol sent))) (xor-self sent)

    same-wrong : ∀ e → W.wrong e ≡ not (does (W.F.decoded e ML.≟ C.symbol sent))
    same-wrong e = cong not (F.same-does (zero-to-decoded e) (decoded-to-zero e)
      (W.F.error e B.≟ 0𝔽) (W.F.decoded e ML.≟ C.symbol sent))

  wrong-count : count W.wrong W.errors ≡ count T.wrong (vectors (V.len 7 r))
  wrong-count = trans (count-filterᵇ (λ e → weight e ≡ᵇ shell) W.wrong (vectors (V.len 7 r)))
    (count-cong (λ e → cong ((weight e ≡ᵇ shell) ∧_) (same-wrong e)) (vectors (V.len 7 r)))

  certified-lower : ∀ ρ L → L * (suc ρ * suc (suc ρ)) ≤
    (2 * suc ρ * T.Events.S Data.Nat.Base.+ T.Events.S) Data.Nat.Base.∸ T.Events.Q →
    L ≤ count W.wrong W.errors
  certified-lower ρ L cert = subst (L ≤_) (sym wrong-count) (T.certified-lower ρ L cert)

  check-lower-sound : ∀ ρ L Slo Qhi → Slo ≤ T.Events.S → T.Events.Q ≤ Qhi →
    T.check-lower ρ L Slo Qhi ≡ true → L ≤ count W.wrong W.errors
  check-lower-sound ρ L Slo Qhi s-bound q-bound checked =
    subst (L ≤_) (sym wrong-count) (T.check-lower-sound ρ L Slo Qhi s-bound q-bound checked)
