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

open import Data.Bool.Base using (false; not)
open import Data.Nat.Base using (z≤n)
open import Data.List.Base using (filterᵇ)
open import Relation.Nullary.Decidable using (yes; no)
open import Probability.FixedWeight using (count-none)
open import Probability.Characters using (count-filterᵇ)

module Wrong (r shell : ℕ) (below : shell < 64 * r) (sent : Byte) where
  module F = Fibre r shell below sent
  errors = filterᵇ (λ e → weight e ≡ᵇ shell) (vectors (V.len 7 r))
  wrong : Vector (V.len 7 r) → Bool
  wrong e = not (does (F.error e B.≟ 0𝔽))

  -- The zero fibre contains no wrong candidates; every nonzero byte fibre
  -- is covered by the balanced-rival bound.
  bound : ∀ y → count (λ e → wrong e ∧ does (F.error e B.≟ y)) errors ≤
    Histogram.balanced r shell (32 * r)
  bound y with y B.≟ 0𝔽
  ... | yes refl = N.≤-trans
    (N.≤-reflexive (count-none _ no-zero errors)) z≤n
    where
    no-zero : ∀ e → (wrong e ∧ does (F.error e B.≟ 0𝔽)) ≡ false
    no-zero e with does (F.error e B.≟ 0𝔽)
    ... | false = refl
    ... | true = refl
  ... | no nz = N.≤-trans
    (N.≤-reflexive (count-filterᵇ (λ e → weight e ≡ᵇ shell)
      (λ e → wrong e ∧ does (F.error e B.≟ y)) (vectors (V.len 7 r))))
    (N.≤-trans (count-mono _ (F.fibre y) (vectors (V.len 7 r)) included) (F.bound y nz))
    where
    left : ∀ {a b : Bool} → a ∧ b ≡ true → a ≡ true
    left {true} {true} _ = refl
    right : ∀ {a b : Bool} → a ∧ b ≡ true → b ≡ true
    right {true} {true} _ = refl
    included : ∀ e → ((weight e ≡ᵇ shell) ∧ (wrong e ∧ does (F.error e B.≟ y))) ≡ true → F.fibre y e ≡ true
    included e h = combine {a = weight e ≡ᵇ shell} {b = does (F.error e B.≟ y)}
      (left {a = weight e ≡ᵇ shell} {b = wrong e ∧ does (F.error e B.≟ y)} h)
      (right {a = wrong e} {b = does (F.error e B.≟ y)}
        (right {a = weight e ≡ᵇ shell} {b = wrong e ∧ does (F.error e B.≟ y)} h))
      where
      combine : ∀ {a b : Bool} → a ≡ true → b ≡ true → a ∧ b ≡ true
      combine refl refl = refl
