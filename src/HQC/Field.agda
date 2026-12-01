{-# OPTIONS --safe --cubical-compatible #-}
module HQC.Field where

open import HQC.Byte
open import HQC.ByteLaws public using (ring)
open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary.Decidable using (Dec; from-yes; map′; _×?_; yes; no)

allBits? : ∀ n {P : Bits n → Set} → (∀ x → Dec (P x)) → Dec (∀ x → P x)
allBits? zero p = map′ (λ h → λ { [] → h }) (λ h → h []) (p [])
allBits? (suc n) p = map′
  (λ { (f , g) (false ∷ xs) → f xs ; (f , g) (true ∷ xs) → g xs })
  (λ h → (λ xs → h (false ∷ xs)) , (λ xs → h (true ∷ xs)))
  (allBits? n (λ xs → p (false ∷ xs)) ×? allBits? n (λ xs → p (true ∷ xs)))

private
  check : ∀ x → Dec (x ≢ 0𝔽 → x ⊗ inverse x ≡ 1𝔽)
  check x with x ≟ 0𝔽
  ... | yes eq = yes (λ nz → ⊥-elim (nz eq))
  ... | no nz = map′ (λ p _ → p) (λ h → h nz) ((x ⊗ inverse x) ≟ 1𝔽)

opaque
  unfolding inverse
  inverse-law : ∀ x → x ≢ 0𝔽 → x ⊗ inverse x ≡ 1𝔽
  inverse-law = from-yes (allBits? 8 check)

open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (_×_)
open import Data.Vec.Base using (Vec; lookup)

Distinct : ∀ {n} → Vec Byte n → Set
Distinct [] = ⊤
Distinct (r ∷ rs) = (∀ i → lookup rs i ⊕ r ≢ 0𝔽) × Distinct rs

open import Relation.Nullary.Decidable using (Dec; yes; ¬?; _×?_)
import Data.Fin.Properties as FP

distinct? : ∀ {n} (rs : Vec Byte n) → Dec (Distinct rs)
distinct? [] = yes tt
distinct? (r ∷ rs) = FP.all? (λ i → ¬? ((lookup rs i ⊕ r) ≟ 0𝔽)) ×? distinct? rs


isZero-sound : ∀ {n} (x : Bits n) → isZero x ≡ true → x ≡ zeros n
isZero-sound [] eq = refl
isZero-sound (false ∷ xs) eq = Relation.Binary.PropositionalEquality.cong (false ∷_) (isZero-sound xs eq)
isZero-sound (true ∷ xs) ()

isZero-nonzero : ∀ x → x ≢ 0𝔽 → isZero x ≡ false
isZero-nonzero x nz with isZero x in test
... | true = ⊥-elim (nz (isZero-sound x test))
... | false = refl

import Algebra.Bundles as A
private module R = A.CommutativeRing ring
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)

xor-zero : ∀ a b → a ⊕ b ≡ 0𝔽 → a ≡ b
xor-zero a b eq = trans (sym (R.+-identityʳ a))
  (trans (cong (a ⊕_) (sym (R.-‿inverseʳ b))) (trans (sym (R.+-assoc a b b))
    (trans (cong (_⊕ b) eq) (R.+-identityˡ b))))

