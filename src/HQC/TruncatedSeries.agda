{-# OPTIONS --safe --without-K #-}
module HQC.TruncatedSeries where

open import HQC.Byte
import HQC.ReedSolomon as RS
open RS using (_⊞_)
open import HQC.SyndromeDecoder using (inner; numeratorCoeffs)
open import HQC.PolynomialAction using (Stream; at)
private module R = RS.L
import Algebra.Properties.CommutativeSemigroup R.+-commutativeSemigroup as Add
import Algebra.Properties.CommutativeSemigroup R.*-commutativeSemigroup as Mul
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base as V using (Vec; []; _∷_; _∷ʳ_; map; lookup)
open import Data.Fin.Base as F using (Fin)
open import Data.List.Base as L using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≗_; refl; sym; trans; cong; cong₂)

unit : Stream
unit zero = 1𝔽
unit (suc j) = 0𝔽

delay : Stream → Stream
delay h zero = 0𝔽
delay h (suc j) = h j

infixl 6 _⊎ˢ_
_⊎ˢ_ : Stream → Stream → Stream
(h ⊎ˢ g) j = h j ⊕ g j

scaleS : Byte → Stream → Stream
scaleS a h j = a ⊗ h j

conv : ∀ {n} → Vec Byte n → Stream → Stream
conv [] h j = 0𝔽
conv (a ∷ p) h j = (a ⊗ h j) ⊕ delay (conv p h) j

delay-cong : ∀ {h g : Stream} → h ≗ g → delay h ≗ delay g
delay-cong eq zero = refl
delay-cong eq (suc j) = eq j

private
  delay-plus : ∀ h g j → delay (h ⊎ˢ g) j ≡ delay h j ⊕ delay g j
  delay-plus h g zero = refl
  delay-plus h g (suc j) = refl

  delay-scale : ∀ a h j → delay (scaleS a h) j ≡ a ⊗ delay h j
  delay-scale a h zero = sym (R.zeroʳ a)
  delay-scale a h (suc j) = refl

conv-cong : ∀ {n} (p : Vec Byte n) {h g} → h ≗ g → conv p h ≗ conv p g
conv-cong [] eq j = refl
conv-cong (a ∷ p) eq j = cong₂ _⊕_ (cong (a ⊗_) (eq j)) (delay-cong (conv-cong p eq) j)

on-sum : ∀ {n} (p : Vec Byte n) h g → conv p (h ⊎ˢ g) ≗ (conv p h ⊎ˢ conv p g)
on-sum [] h g j = refl
on-sum (a ∷ p) h g j rewrite R.distribˡ a (h j) (g j) =
  trans (cong (_ ⊕_) (trans (delay-cong (on-sum p h g) j) (delay-plus (conv p h) (conv p g) j)))
    (Add.medial (a ⊗ h j) (a ⊗ g j) (delay (conv p h) j) (delay (conv p g) j))

on-scale : ∀ {n} (p : Vec Byte n) a h → conv p (scaleS a h) ≗ scaleS a (conv p h)
on-scale [] a h j = sym (R.zeroʳ a)
on-scale (c ∷ p) a h j = trans (cong₂ _⊕_ (Mul.x∙yz≈y∙xz c a (h j))
  (trans (delay-cong (on-scale p a h) j) (delay-scale a (conv p h) j))) (sym (R.distribˡ a (c ⊗ h j) _))

on-delay : ∀ {n} (p : Vec Byte n) h → conv p (delay h) ≗ delay (conv p h)
on-delay [] h zero = refl
on-delay [] h (suc j) = refl
on-delay (a ∷ p) h zero = trans (cong (_⊕ 0𝔽) (R.zeroʳ a)) refl
on-delay (a ∷ p) h (suc j) = cong ((a ⊗ h j) ⊕_) (on-delay p h j)

by-sum : ∀ {n} (p q : Vec Byte n) h → conv (p ⊞ q) h ≗ (conv p h ⊎ˢ conv q h)
by-sum [] [] h j = refl
by-sum (a ∷ p) (b ∷ q) h j = trans (cong₂ _⊕_ (R.distribʳ (h j) a b)
  (trans (delay-cong (by-sum p q h) j) (delay-plus (conv p h) (conv q h) j)))
  (Add.medial (a ⊗ h j) (b ⊗ h j) (delay (conv p h) j) (delay (conv q h) j))

by-scale : ∀ {n} a (p : Vec Byte n) h → conv (map (a ⊗_) p) h ≗ scaleS a (conv p h)
by-scale a [] h j = sym (R.zeroʳ a)
by-scale a (c ∷ p) h j = trans (cong₂ _⊕_ (R.*-assoc a c (h j))
  (trans (delay-cong (by-scale a p h) j) (delay-scale a (conv p h) j))) (sym (R.distribˡ a (c ⊗ h j) _))

by-pad : ∀ {n} (p : Vec Byte n) h → conv (p ∷ʳ 0𝔽) h ≗ conv p h
by-pad [] h zero rewrite R.zeroˡ (h zero) = refl
by-pad [] h (suc j) rewrite R.zeroˡ (h (suc j)) = refl
by-pad (a ∷ p) h j = cong ((a ⊗ h j) ⊕_) (delay-cong (by-pad p h) j)

by-unit : ∀ {n} (p : Vec Byte n) → conv p unit ≗ at p
by-unit [] j = refl
by-unit (a ∷ p) zero = trans (R.+-identityʳ _) (R.*-identityʳ a)
by-unit (a ∷ p) (suc j) rewrite R.zeroʳ a | R.+-identityˡ (conv p unit j) = by-unit p j

-- At clock j the BM history holds precisely y[j-1], ..., y[0].
past : Stream → ℕ → List Byte
past y zero = []
past y (suc j) = y j ∷ past y j

history : ∀ {n} (p : Vec Byte n) y j → inner p (past y j) ≡ delay (conv p y) j
history [] y zero = refl
history [] y (suc j) = refl
history (a ∷ p) y zero = refl
history (a ∷ p) y (suc j) = cong ((a ⊗ y j) ⊕_) (history p y j)

sample : Stream → ℕ → ℕ → List Byte
sample y j zero = []
sample y j (suc n) = y j ∷ sample y (suc j) n

advance : ∀ {n} → Fin n → ℕ → ℕ
advance F.zero j = j
advance (F.suc i) j = advance i (suc j)

-- Checking a generating-series equation is sufficient to identify the
-- actual coefficient loop. Extra high syndromes are never accessed.
emit : ∀ {n k} (full : Vec Byte n) (cs target : Vec Byte k) y j extra →
  (∀ i → lookup target i ≡ lookup cs i ⊕ conv (1𝔽 ∷ full) y (advance i j)) →
  numeratorCoeffs full cs (sample y j (k Data.Nat.Base.+ extra)) (past y j) ≡ target
emit full [] [] y j extra eq = refl
emit full (a ∷ cs) (b ∷ target) y j extra eq = cong₂ _∷_
  (trans (cong (λ h → a ⊕ (y j ⊕ h)) (history full y j))
    (trans (cong (λ z → a ⊕ (z ⊕ delay (conv full y) j)) (sym (R.*-identityˡ (y j)))) (sym (eq F.zero))))
  (emit full cs target y (suc j) extra (λ i → eq (F.suc i)))
