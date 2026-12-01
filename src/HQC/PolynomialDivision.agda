{-# OPTIONS --safe --without-K #-}
module HQC.PolynomialDivision where

open import HQC.Byte
import HQC.ReedSolomon as RS
open RS using (eval; last; step; remainder)
private module R = RS.L
import Algebra.Properties.CommutativeSemigroup R.+-commutativeSemigroup as Add
import Algebra.Properties.CommutativeSemigroup R.*-commutativeSemigroup as Mul
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Vec.Base as V using (Vec; []; _∷_; _∷ʳ_; _++_; replicate)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)

-- Return the coefficient cancelled at each iteration of the existing
-- monic division. The quotient has room for leading zero coefficients.
divide : ∀ {p n} → Vec Byte p → Vec Byte n → Vec Byte n × Vec Byte p
divide {p} g [] = [] , replicate p 0𝔽
divide g (a ∷ as) with divide g as
... | q , r = (last (a ∷ r) ∷ q) , step g (a ∷ r)

same-remainder : ∀ {p n} (g : Vec Byte p) (w : Vec Byte n) → proj₂ (divide g w) ≡ remainder g w
same-remainder g [] = refl
same-remainder g (a ∷ as) with divide g as | same-remainder g as
... | q , r | eq = cong (λ v → step g (a ∷ v)) eq

restore : ∀ {p} → Vec Byte p → Byte → Vec Byte p → Vec Byte (suc p)
restore [] h [] = h ∷ []
restore (g ∷ gs) h (r ∷ rs) = (r ⊕ (h ⊗ g)) ∷ restore gs h rs

private
  invol : ∀ a b → (a ⊕ b) ⊕ b ≡ a
  invol a b = trans (R.+-assoc a b b) (trans (cong (a ⊕_) (R.-‿inverseʳ b)) (R.+-identityʳ a))

undo-step : ∀ {p} (g : Vec Byte p) (w : Vec Byte (suc p)) → restore g (last w) (step g w) ≡ w
undo-step [] (a ∷ []) = refl
undo-step (b ∷ bs) (a ∷ as) = cong₂ _∷_ (invol a (last as ⊗ b)) (undo-step bs as)

-- Low-to-high coefficient multiplication with its unconsumed carry.
-- The generator has implicit leading coefficient one.
compose : ∀ {p n} → Vec Byte p → Vec Byte n → Vec Byte p → Vec Byte (n + p)
compose g [] r = r
compose g (h ∷ q) r with restore g h r
... | a ∷ rs = a ∷ compose g q rs

-- Exact coefficient identity, including all high zero coefficients.
reconstruct : ∀ {p n} (g : Vec Byte p) (w : Vec Byte n) →
  compose g (proj₁ (divide g w)) (proj₂ (divide g w)) ≡ w ++ replicate p 0𝔽
reconstruct g [] = refl
reconstruct g (a ∷ as) with divide g as | reconstruct g as
... | q , r | ih rewrite undo-step g (a ∷ r) = cong (a ∷_) ih

private
  eval-zero : ∀ p x → eval (replicate p 0𝔽) x ≡ 0𝔽
  eval-zero zero x = refl
  eval-zero (suc p) x rewrite eval-zero p x | R.zeroʳ x = refl

  rearrange : ∀ a x m h q r →
    (m ⊗ (h ⊕ (x ⊗ q))) ⊕ ((a ⊕ (x ⊗ r)) ⊕ (h ⊗ m)) ≡ a ⊕ (x ⊗ ((m ⊗ q) ⊕ r))
  rearrange a x m h q r rewrite R.distribˡ m h (x ⊗ q) | R.*-comm h m
    | Mul.x∙yz≈y∙xz m x q | Add.xy∙z≈xz∙y a (x ⊗ r) (m ⊗ h)
    | Add.medial (m ⊗ h) (x ⊗ (m ⊗ q)) (a ⊕ (m ⊗ h)) (x ⊗ r)
    | Add.x∙yz≈y∙xz (m ⊗ h) a (m ⊗ h) | R.-‿inverseʳ (m ⊗ h) | R.+-identityʳ a
    | R.distribˡ x (m ⊗ q) r = refl

division-eval : ∀ {p n} (g : Vec Byte p) (w : Vec Byte n) x →
  (eval (g ∷ʳ 1𝔽) x ⊗ eval (proj₁ (divide g w)) x) ⊕ eval (proj₂ (divide g w)) x ≡ eval w x
division-eval {p} g [] x rewrite eval-zero p x | R.zeroʳ (eval (g ∷ʳ 1𝔽) x) = refl
division-eval g (a ∷ as) x with divide g as | division-eval g as x
... | q , r | ih rewrite RS.cancel-eval g (a ∷ r) x =
  trans (rearrange a x (eval (g ∷ʳ 1𝔽) x) (last (a ∷ r)) (eval q x) (eval r x)) (cong (λ y → a ⊕ (x ⊗ y)) ih)
