{-# OPTIONS --safe --without-K #-}
-- A fixed-profile product using the checked RM byte-fibre bound.
module HQC.Model2RMProfile where

open import Data.Nat.Base using (ℕ; _*_; _∸_; _≤_; _<_)
open import Data.Bool.Base using (Bool; true; not; _∧_)
open import Data.Fin.Base using (Fin)
open import Data.List.Membership.Propositional using (_∈_)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_)
open import Probability.FixedWeight using (Vector; count; total)
import Probability.Finite as F
open import HQC.Byte using (Byte)
import HQC.Byte as B
import HQC.ReedMullerVectors as V
import HQC.Model2ContextProduct as Context
import HQC.Model2ByteFibre as RMFibre
import HQC.ReedMullerShellHistogram as Histogram

module Selected {A : Set} (FA : F.Finite (P.setoid A)) (k : ℕ)
  (q : Fin k → A → Bool) (r shell : ℕ) (below : shell < 64 * r) (sent : Byte) where
  module C = Context.Selected FA k q
  module W = RMFibre.Wrong r shell below sent
  Error = Vector (V.len 7 r)

  -- A fixed nonpivot profile contributes its block lower counts times L-A.
  -- The sole exceptional output may depend on the complete context.
  bound : (excluded : C.Ctx → Error → Bool) (L : ℕ) (block-lower : Fin k → ℕ) →
    (∀ i → block-lower i ≤ count (q i) (F.Finite.elements FA)) →
    L ≤ count W.wrong W.errors →
    (∀ c → c ∈ C.selected → ∀ x y → (excluded c x ∧ W.wrong x) ≡ true →
      (excluded c y ∧ W.wrong y) ≡ true → W.F.error x ≡ W.F.error y) →
    F.product FA block-lower * (L ∸ Histogram.balanced r shell (32 * r)) ≤
    total (λ c → count (λ x → not (excluded c x) ∧ W.wrong x) W.errors) C.selected
  bound excluded L block-lower block-bounds lower unique =
    C.bound-with-block-lowers (λ _ → W.errors) (λ _ → W.wrong) excluded (λ _ → W.F.error)
      B._≟_ L (Histogram.balanced r shell (32 * r)) block-lower block-bounds
      (λ _ _ → lower) unique (λ _ _ → W.bound)
