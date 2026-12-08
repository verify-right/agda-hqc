{-# OPTIONS --safe --without-K #-}
-- Relate byte-error fibres to nearest affine-symbol fibres.
module HQC.Model2ByteFibre where

open import Data.Nat.Base using (ℕ; _*_; _≤_; _<_; _≡ᵇ_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; _∧_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary.Decidable using (does; dec-true)
open import Probability.FixedWeight using (Vector; weight; vectors; count)
open import Probability.IncidenceSelection using (count-mono)
open import Probability.Finite using (does-true)
open import HQC.Byte using (Byte; 0𝔽; _⊕_)
import HQC.Byte as B
import HQC.Concatenated as C
import HQC.ReedMuller as RM
import HQC.ReedMullerVectors as V
import HQC.ReedMullerUnflatten as U
import HQC.MaximumLikelihood as ML
import HQC.Model2RivalFibre as Rival
import HQC.Model2Symbol as Symbol
import HQC.ReedMullerShellHistogram as Histogram
open import HQC.TieFairness using (_⊞_; _⊕ˢ_; ⊕-cancel)

module Fibre (r shell : ℕ) (below : shell < 64 * r) (sent : Byte) where
  block = U.block {d = 7} {r = r}
  decoded : Vector (V.len 7 r) → RM.Symbol 7
  decoded e = RM.decode (block e ⊞ RM.encode r (C.symbol sent))
  error : Vector (V.len 7 r) → Byte
  error e = C.pack (decoded e) ⊕ sent

  fibre : Byte → Vector (V.len 7 r) → Bool
  fibre y e = (weight e ≡ᵇ shell) ∧ does (error e B.≟ y)

  private
    left : ∀ {a b : Bool} → a ∧ b ≡ true → a ≡ true
    left {true} {true} _ = refl
    right : ∀ {a b : Bool} → a ∧ b ≡ true → b ≡ true
    right {true} {true} _ = refl
    combine : ∀ {a b : Bool} → a ≡ true → b ≡ true → a ∧ b ≡ true
    combine refl refl = refl

    decoded-eq : ∀ e y → error e ≡ y → decoded e ≡ C.symbol y ⊕ˢ C.symbol sent
    decoded-eq e y eq = trans (sym (⊕-cancel (decoded e) (C.symbol sent)))
      (cong (_⊕ˢ C.symbol sent)
        (trans (sym (trans (Symbol.symbol-add (C.pack (decoded e)) sent)
          (cong (_⊕ˢ C.symbol sent) (Symbol.symbol-pack (decoded e))))) (cong C.symbol eq)))

  -- A nonzero byte error is a nonzero affine difference; its output fibre
  -- is bounded by the weak balanced-rival overlap count, ties included.
  bound : ∀ y → y ≢ 0𝔽 → count (fibre y) (vectors (V.len 7 r)) ≤ Histogram.balanced r shell (32 * r)
  bound y nz = N.≤-trans
    (count-mono (fibre y) (Rival.Nonzero.fibre r shell below (C.symbol sent) (C.symbol y))
      (vectors (V.len 7 r)) included)
    (Rival.Nonzero.bound r shell below (C.symbol sent) (C.symbol y) (Symbol.symbol-nonzero y nz))
    where
    included : ∀ e → fibre y e ≡ true → Rival.Nonzero.fibre r shell below (C.symbol sent) (C.symbol y) e ≡ true
    included e h = combine (left h) (dec-true (decoded e ML.≟ (C.symbol y ⊕ˢ C.symbol sent))
      (decoded-eq e y (does-true (error e B.≟ y) (right h))))
