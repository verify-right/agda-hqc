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
import HQC.Field
import HQC.BMBarycentricPivot
import Data.Vec.Base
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

  -- A context supplies the distinct error nodes and other nonzero error
  -- magnitudes used by the checked barycentric construction.
  module Barycentric {t : ℕ} (excluded : C.Ctx → Error → Bool) where
    private
      right-true : ∀ {a b : Bool} → a ∧ b ≡ true → b ≡ true
      right-true {true} {true} _ = P.refl

    record Data (c : C.Ctx) : Set where
      field
        β : Byte
        nodes magnitudes : Data.Vec.Base.Vec Byte t
        distinct : HQC.Field.Distinct (β Data.Vec.Base.∷ nodes)
        βnz : β P.≢ HQC.Byte.0𝔽
        nonzero : ∀ i → Data.Vec.Base.lookup (β Data.Vec.Base.∷ nodes) i P.≢ HQC.Byte.0𝔽
        active : ∀ i → Data.Vec.Base.lookup magnitudes i P.≢ HQC.Byte.0𝔽
      module Pivot = HQC.BMBarycentricPivot.First β nodes magnitudes distinct βnz nonzero active
      field
        output-nonzero : ∀ x → W.wrong x ≡ true → W.F.error x P.≢ HQC.Byte.0𝔽
        exceptional : ∀ x (ex : (excluded c x ∧ W.wrong x) ≡ true) →
          Pivot.For.C.D (W.F.error x) (output-nonzero x (right-true ex)) ≡ HQC.Byte.0𝔽

    -- The exception-uniqueness premise of the fixed-profile bound is now
    -- supplied by the checked barycentric pivot theorem in each context.
    barycentric-bound : (L : ℕ) (block-lower : Fin k → ℕ) →
      (∀ i → block-lower i ≤ count (q i) (F.Finite.elements FA)) →
      L ≤ count W.wrong W.errors →
      (∀ c → c ∈ C.selected → Data c) →
      F.product FA block-lower * (L ∸ Histogram.balanced r shell (32 * r)) ≤
      total (λ c → count (λ x → not (excluded c x) ∧ W.wrong x) W.errors) C.selected
    barycentric-bound L block-lower blocks lower data-for = bound excluded L block-lower blocks lower unique
      where
      unique : ∀ c → c ∈ C.selected → ∀ x y → (excluded c x ∧ W.wrong x) ≡ true →
        (excluded c y ∧ W.wrong y) ≡ true → W.F.error x ≡ W.F.error y
      unique c mem x y ex ey = D.Pivot.unique (W.F.error x) (W.F.error y)
        (D.output-nonzero x (right-true ex)) (D.output-nonzero y (right-true ey))
        (D.exceptional x ex) (D.exceptional y ey)
        where module D = Data (data-for c mem)
