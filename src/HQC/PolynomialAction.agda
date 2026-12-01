{-# OPTIONS --safe --without-K #-}
module HQC.PolynomialAction where

open import HQC.Byte
import HQC.ReedSolomon as RS
open import HQC.KeyEquation using (apply)
open import HQC.PolynomialDivision using (restore; undo-step; divide)
private module R = RS.L
import Algebra.Properties.CommutativeSemigroup R.+-commutativeSemigroup as Add
open import Data.Nat.Base using (ℕ; suc; zero; _+_; _⊔_)
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_; map; replicate)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≗_; refl; cong; cong₂; sym; trans)

-- A polynomial acts on a sequence by substituting the forward shift for X.
-- An impulse recovers an individual coefficient, including implicit high zeros.
Stream = ℕ → Byte
Poly = Σ ℕ (Vec Byte)
pack : ∀ {n} → Vec Byte n → Poly
pack v = _ , v

act : Poly → Stream → Stream
act (_ , v) = apply v

infix 4 _≃_ _∣_
_≃_ : Poly → Poly → Set
p ≃ q = ∀ f → act p f ≗ act q f

at : ∀ {n} → Vec Byte n → ℕ → Byte
at [] k = 0𝔽
at (x ∷ xs) zero = x
at (x ∷ xs) (suc k) = at xs k

-- delta k viewed from offset j, avoiding arithmetic on indices.
delta : ℕ → Stream
delta zero zero = 1𝔽
delta zero (suc _) = 0𝔽
delta (suc _) zero = 0𝔽
delta (suc k) (suc j) = delta k j

apply-cong : ∀ {n} (v : Vec Byte n) {f g} → f ≗ g → apply v f ≗ apply v g
apply-cong [] eq j = refl
apply-cong (a ∷ v) eq j = cong₂ _⊕_ (cong (a ⊗_) (eq j)) (apply-cong v eq (suc j))

shift : ∀ {n} (v : Vec Byte n) f j → apply v f (suc j) ≡ apply v (λ i → f (suc i)) j
shift [] f j = refl
shift (a ∷ v) f j = cong ((a ⊗ f (suc j)) ⊕_) (shift v f (suc j))

private
  zero-stream : ∀ {n} (v : Vec Byte n) j → apply v (λ _ → 0𝔽) j ≡ 0𝔽
  zero-stream [] j = refl
  zero-stream (a ∷ v) j rewrite R.zeroʳ a | zero-stream v (suc j) = refl

impulse : ∀ {n} (v : Vec Byte n) k → apply v (delta k) 0 ≡ at v k
impulse [] k = refl
impulse (a ∷ v) zero = trans (cong₂ _⊕_ (R.*-identityʳ a)
  (trans (shift v (delta 0) 0) (zero-stream v 0))) (R.+-identityʳ a)
impulse (a ∷ v) (suc k) = trans (cong₂ _⊕_ (R.zeroʳ a)
  (trans (shift v (delta (suc k)) 0) (impulse v k))) (R.+-identityˡ (at v k))

coefficients : ∀ {p q} → p ≃ q → at (proj₂ p) ≗ at (proj₂ q)
coefficients {p} {q} eq k = trans (sym (impulse (proj₂ p) k)) (trans (eq (delta k) 0) (impulse (proj₂ q) k))

add : ∀ {n m} → Vec Byte n → Vec Byte m → Vec Byte (n ⊔ m)
add [] v = v
add (a ∷ u) [] = a ∷ u
add (a ∷ u) (b ∷ v) = (a ⊕ b) ∷ add u v

add-law : ∀ {n m} (u : Vec Byte n) (v : Vec Byte m) f j → apply (add u v) f j ≡ apply u f j ⊕ apply v f j
add-law [] v f j = sym (R.+-identityˡ _)
add-law (a ∷ u) [] f j = sym (R.+-identityʳ _)
add-law (a ∷ u) (b ∷ v) f j rewrite R.distribʳ (f j) a b | add-law u v f (suc j) =
  Add.medial (a ⊗ f j) (b ⊗ f j) (apply u f (suc j)) (apply v f (suc j))

scale-law : ∀ {n} a (v : Vec Byte n) f j → apply (map (a ⊗_) v) f j ≡ a ⊗ apply v f j
scale-law a [] f j = sym (R.zeroʳ a)
scale-law a (b ∷ v) f j rewrite scale-law a v f (suc j) | R.*-assoc a b (f j) = sym (R.distribˡ a (b ⊗ f j) _)

productP : ∀ {n m} → Vec Byte n → Vec Byte m → Poly
productP [] v = pack []
productP (a ∷ u) v = pack (add (map (a ⊗_) v) (0𝔽 ∷ proj₂ (productP u v)))

product-law : ∀ {n m} (u : Vec Byte n) (v : Vec Byte m) f j → act (productP u v) f j ≡ apply u (apply v f) j
product-law [] v f j = refl
product-law (a ∷ u) v f j = trans (add-law (map (a ⊗_) v) (0𝔽 ∷ proj₂ (productP u v)) f j)
  (cong₂ _⊕_ (scale-law a v f j) (trans (cong₂ _⊕_ (R.zeroˡ (f j)) (product-law u v f (suc j))) (R.+-identityˡ _)))

infixl 6 _+ᵖ_
infixl 7 _*ᵖ_
_+ᵖ_ _*ᵖ_ : Poly → Poly → Poly
(_ , a) +ᵖ (_ , b) = pack (add a b)
(_ , a) *ᵖ (_ , b) = productP a b

_∣_ : Poly → Poly → Set
d ∣ a = Σ Poly (λ q → a ≃ q *ᵖ d)

distribute : ∀ {n} (v : Vec Byte n) f g j → apply v (λ k → f k ⊕ g k) j ≡ apply v f j ⊕ apply v g j
distribute [] f g j = refl
distribute (a ∷ v) f g j rewrite R.distribˡ a (f j) (g j) | distribute v f g (suc j) =
  Add.medial (a ⊗ f j) (a ⊗ g j) (apply v f (suc j)) (apply v g (suc j))

zero-coeffs : ∀ n f j → apply (replicate n 0𝔽) f j ≡ 0𝔽
zero-coeffs zero f j = refl
zero-coeffs (suc n) f j rewrite R.zeroˡ (f j) | zero-coeffs n f (suc j) = refl

private
  restore-law : ∀ {p} (g : Vec Byte p) h (r : Vec Byte p) f j →
    apply (restore g h r) f j ≡ (h ⊗ apply (g ∷ʳ 1𝔽) f j) ⊕ apply r f j
  restore-law [] h [] f j rewrite R.*-identityˡ (f j) | R.+-identityʳ (f j) = refl
  restore-law (g ∷ gs) h (r ∷ rs) f j rewrite R.distribʳ (f j) r (h ⊗ g) | restore-law gs h rs f (suc j)
    | R.*-assoc h g (f j) | R.distribˡ h (g ⊗ f j) (apply (gs ∷ʳ 1𝔽) f (suc j)) =
    trans (cong (_⊕ _) (R.+-comm (r ⊗ f j) (h ⊗ (g ⊗ f j)))) (Add.medial _ _ _ _)

-- The monic division identity holds on every sequence. In particular
-- it holds coefficient by coefficient, even beyond the field size.
divide-law : ∀ {p n} (g : Vec Byte p) (w : Vec Byte n) f j →
  apply w f j ≡ apply (proj₁ (divide g w)) (apply (g ∷ʳ 1𝔽) f) j ⊕ apply (proj₂ (divide g w)) f j
divide-law {p} g [] f j = sym (trans (cong (0𝔽 ⊕_) (zero-coeffs p f j)) refl)
divide-law g (a ∷ as) f j with divide g as | divide-law g as f (suc j)
... | q , r | ih = trans (cong ((a ⊗ f j) ⊕_) ih)
  (trans (Add.x∙yz≈xz∙y (a ⊗ f j) u v)
  (trans (cong (_⊕ u) (trans (sym (cong (λ w → apply w f j) (undo-step g (a ∷ r))))
                              (restore-law g h rem f j)))
         (Add.xy∙z≈xz∙y (h ⊗ apply (g ∷ʳ 1𝔽) f j) (apply rem f j) u)))
  where
  h = RS.last (a ∷ r)
  rem = RS.step g (a ∷ r)
  u = apply q (apply (g ∷ʳ 1𝔽) f) (suc j)
  v = apply r f (suc j)
