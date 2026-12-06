{-# OPTIONS --safe --without-K #-}
module HQC.MinimumDistance where

open import HQC.Byte
open import HQC.SymbolDistance using (distance)
import HQC.SymbolDistance as D
import HQC.ReedSolomon as RS
import HQC.SyndromeDecoder as S
open import HQC.Field using (Distinct)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Vec.Base as V using (Vec; []; _∷_; _++_; lookup)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong)

private
  same : ∀ {k} (m : Vec Byte k) → distance m m ≡ 0
  same [] = refl
  same (x ∷ m) with x ≟ x
  ... | yes _ = same m
  ... | no neq = Data.Empty.⊥-elim (neq refl)
    where import Data.Empty

  prepend : ∀ {p k} (a b : Vec Byte p) (u v : Vec Byte k) →
    distance (a ++ u) (b ++ v) ≤ p + distance u v
  prepend [] [] u v = N.≤-refl
  prepend (a ∷ as) (b ∷ bs) u v with a ≟ b
  ... | yes _ = N.m≤n⇒m≤1+n (prepend as bs u v)
  ... | no _ = s≤s (prepend as bs u v)

-- Systematic encoding appends the message after exactly 2t parity bytes.
-- Changing one data byte meets the lower bound, whatever the other bytes.
module Code (t k : ℕ) where
  open S.Code t (suc k) using (n; p; roots)
  module At (ds : Distinct (S.powers n 1𝔽)) (nz : ∀ i → lookup (S.powers n 1𝔽) i ≢ 0𝔽)
    (g : Vec Byte p) (root : ∀ i → RS.eval (g V.∷ʳ 1𝔽) (lookup roots i) ≡ 0𝔽) where
    module G = D.Code.Geometry t (suc k) ds nz g root

    minimum-attained : ∀ a b → a ≢ b → ∀ m →
      distance (RS.encode g (a ∷ m)) (RS.encode g (b ∷ m)) ≡ suc p
    minimum-attained a b neq m = N.≤-antisym upper lower
      where
      u = a ∷ m
      v = b ∷ m
      lower = N.≰⇒> (λ h → neq (cong V.head (G.close-codewords u v h)))
      bound : distance u v ≡ 1
      bound with a ≟ b
      ... | yes eq = Data.Empty.⊥-elim (neq eq)
        where import Data.Empty
      ... | no _ = cong suc (same m)
      upper = N.≤-trans (prepend (RS.parity g u) (RS.parity g v) u v)
        (N.≤-reflexive (Relation.Binary.PropositionalEquality.trans (cong (p +_) bound) (N.+-comm p 1)))
