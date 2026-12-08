{-# OPTIONS --safe --without-K #-}
-- Byte and affine-symbol operations used by RM output fibres.
module HQC.Model2Symbol where

open import Data.Bool.Base using (Bool)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import HQC.Byte using (Byte; 0𝔽; _⊕_)
import HQC.Concatenated as C
import HQC.ReedMuller as RM
open import HQC.TieFairness using (_⊕ˢ_; 0ˢ)

symbol-pack : ∀ s → C.symbol (C.pack s) ≡ s
symbol-pack (g ∷ f ∷ e ∷ d ∷ c ∷ b ∷ a ∷ [] , h) = refl

symbol-add : ∀ a b → C.symbol (a ⊕ b) ≡ C.symbol a ⊕ˢ C.symbol b
symbol-add (a₀ ∷ a₁ ∷ a₂ ∷ a₃ ∷ a₄ ∷ a₅ ∷ a₆ ∷ a₇ ∷ [])
  (b₀ ∷ b₁ ∷ b₂ ∷ b₃ ∷ b₄ ∷ b₅ ∷ b₆ ∷ b₇ ∷ []) = refl

symbol-zero : C.symbol 0𝔽 ≡ 0ˢ
symbol-zero = refl

symbol-nonzero : ∀ b → b ≢ 0𝔽 → C.symbol b ≢ 0ˢ
symbol-nonzero b nz eq = nz (trans (sym (C.pack-symbol b)) (trans (cong C.pack eq) refl))
