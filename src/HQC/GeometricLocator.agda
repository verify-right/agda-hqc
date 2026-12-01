{-# OPTIONS --safe --without-K #-}
module HQC.GeometricLocator where

open import HQC.Byte
open import HQC.Field using (inverse-law; isZero-sound; isZero-nonzero)
import HQC.ReedSolomon as RS
open RS.L
  using (+-identityʳ; +-identityˡ; *-identityʳ; *-identityˡ; *-assoc; distribʳ;
         zeroʳ; zeroˡ; -‿inverseʳ; +-assoc; +-comm)
open import HQC.SyndromeDecoder using (orbit; run; shift; inner; locator)
open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Nat.Properties as N
open import Data.Vec.Base as V using (Vec; _∷_; []; replicate; zipWith; truncate; toList)
open import Data.List.Base as L using (List; []; _∷_)
open import Data.Bool.Base using (true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst)

linear : ∀ n → Byte → Byte → Vec Byte (suc (suc n))
linear n a b = a ∷ b ∷ replicate n 0𝔽

inner-zeros : ∀ n hist → inner (replicate n 0𝔽) hist ≡ 0𝔽
inner-zeros zero hist = refl
inner-zeros (suc n) [] = refl
inner-zeros (suc n) (a ∷ hist) rewrite zeroˡ a | inner-zeros n hist = refl

inner-tap : ∀ n β a hist → inner (β ∷ replicate n 0𝔽) (a ∷ hist) ≡ β ⊗ a
inner-tap n β a hist rewrite inner-zeros n hist = +-identityʳ (β ⊗ a)

private
  trunc-zero : ∀ n → truncate (N.n≤1+n n) (replicate (suc n) 0𝔽) ≡ replicate n 0𝔽
  trunc-zero zero = refl
  trunc-zero (suc n) = cong (0𝔽 ∷_) (trunc-zero n)

  initial-shift : ∀ n → shift (linear n 1𝔽 0𝔽) ≡ linear n 0𝔽 1𝔽
  initial-shift n = cong (λ v → 0𝔽 ∷ 1𝔽 ∷ v) (trunc-zero n)

  add-zeros : ∀ n q → zipWith (λ a b → a ⊕ (q ⊗ b)) (replicate n 0𝔽) (replicate n 0𝔽) ≡ replicate n 0𝔽
  add-zeros zero q = refl
  add-zeros (suc n) q rewrite zeroʳ q = cong (0𝔽 ∷_) (add-zeros n q)

  tap-update : ∀ n c q → zipWith (λ a b → a ⊕ (q ⊗ b)) (linear n 1𝔽 c) (linear n 0𝔽 1𝔽)
    ≡ linear n 1𝔽 (c ⊕ q)
  tap-update n c q rewrite zeroʳ q | *-identityʳ q | add-zeros n q = refl

  stable : ∀ n l β a hist deg saved sd old →
    run (toList (orbit l β (β ⊗ a))) (a ∷ hist) (linear n 1𝔽 β) deg saved sd old ≡ linear n 1𝔽 β
  stable n zero β a hist deg saved sd old = refl
  stable n (suc l) β a hist deg saved sd old rewrite inner-tap n β a hist | -‿inverseʳ (β ⊗ a) =
    stable n l β (β ⊗ a) (a ∷ hist) deg (shift saved) (suc sd) old

  adjust : ∀ β s → s ≢ 0𝔽 → s ⊕ (((β ⊗ s) ⊕ (s ⊗ s)) ⊗ inverse s) ≡ β
  adjust β s nz rewrite sym (distribʳ s β s) | *-assoc (β ⊕ s) s (inverse s)
    | inverse-law s nz | *-identityʳ (β ⊕ s) | +-comm β s | sym (+-assoc s s β)
    | -‿inverseʳ s = +-identityˡ β

  second : ∀ n l β s → s ≢ 0𝔽 →
    run ((β ⊗ s) ∷ toList (orbit l β (β ⊗ (β ⊗ s)))) (s ∷ []) (linear n 1𝔽 s) 1 (linear n 0𝔽 1𝔽) 1 s
      ≡ linear n 1𝔽 β
  second n l β s nz rewrite inner-tap n s s [] with isZero ((β ⊗ s) ⊕ (s ⊗ s)) in test
  ... | true = trans (cong (λ c → run rest hist (linear n 1𝔽 c) 1 (shift (linear n 0𝔽 1𝔽)) 2 s) eq)
      (stable n l β (β ⊗ s) (s ∷ []) 1 (shift (linear n 0𝔽 1𝔽)) 2 s)
    where
    rest = toList (orbit l β (β ⊗ (β ⊗ s)))
    hist = (β ⊗ s) ∷ s ∷ []
    d = (β ⊗ s) ⊕ (s ⊗ s)
    eq : s ≡ β
    eq = trans (sym (+-identityʳ s)) (trans (cong (s ⊕_) (sym (trans
      (cong (_⊗ inverse s) (isZero-sound d test)) (zeroˡ (inverse s))))) (adjust β s nz))
  ... | false rewrite tap-update n s (((β ⊗ s) ⊕ (s ⊗ s)) ⊗ inverse s) | adjust β s nz =
    stable n l β (β ⊗ s) (s ∷ []) 1 (shift (linear n 0𝔽 1𝔽)) 2 s

  first : ∀ n s ss → s ≢ 0𝔽 →
    locator (suc n) (s ∷ ss) ≡ run ss (s ∷ []) (linear n 1𝔽 s) 1 (linear n 0𝔽 1𝔽) 1 s
  first n s ss nz rewrite +-identityʳ s | isZero-nonzero s nz =
    cong₂ (λ sig saved → run ss (s ∷ []) sig 1 saved 1 s) update (initial-shift n)
    where
    q = s ⊗ inverse 1𝔽
    start = linear n 1𝔽 0𝔽
    update : zipWith (λ a b → a ⊕ (q ⊗ b)) start (shift start) ≡ linear n 1𝔽 s
    update = trans (cong (zipWith (λ a b → a ⊕ (q ⊗ b)) start) (initial-shift n))
      (trans (tap-update n 0𝔽 q) (cong (linear n 1𝔽) (trans (+-identityˡ q)
        (trans (cong (s ⊗_) inverse-one) (*-identityʳ s)))))

-- The first nonzero discrepancy initializes the degree-one locator. The
-- second either updates its slope or proves that it already has that slope.
locator-geometric : ∀ n l β s → s ≢ 0𝔽 →
  locator (suc n) (toList (orbit (suc (suc l)) β s)) ≡ linear n 1𝔽 β
locator-geometric n l β s nz = trans (first n s (toList (orbit (suc l) β (β ⊗ s))) nz) (second n l β s nz)
