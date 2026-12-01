{-# OPTIONS --safe --cubical-compatible #-}
module HQC.ByteLaws where

open import HQC.Byte
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Bool.Base using (Bool; false; true; _xor_)
import Data.Bool.Properties as B
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using ([]; _∷_)
import Data.Fin.Base as F
import Data.Fin.Properties as FP
open import Data.Product.Base using (_,_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; trans; cong; cong₂; sym)
module F₂ = CommutativeRing B.xor-∧-commutativeRing
import Algebra.Properties.CommutativeSemigroup F₂.+-commutativeSemigroup as X

private
  idˡ : ∀ {n} (x : Bits n) → zeros n ⊕ x ≡ x
  idˡ [] = refl
  idˡ (b ∷ bs) = cong (b ∷_) (idˡ bs)

  comm : ∀ {n} (x y : Bits n) → x ⊕ y ≡ y ⊕ x
  comm [] [] = refl
  comm (a ∷ as) (b ∷ bs) = cong₂ _∷_ (B.xor-comm a b) (comm as bs)

  idʳ : ∀ {n} (x : Bits n) → x ⊕ zeros n ≡ x
  idʳ x = trans (comm x (zeros _)) (idˡ x)

  assoc : ∀ {n} (x y z : Bits n) → (x ⊕ y) ⊕ z ≡ x ⊕ (y ⊕ z)
  assoc [] [] [] = refl
  assoc (a ∷ as) (b ∷ bs) (c ∷ cs) = cong₂ _∷_ (B.xor-assoc a b c) (assoc as bs cs)

  self : ∀ {n} (x : Bits n) → x ⊕ x ≡ zeros n
  self [] = refl
  self (a ∷ as) = cong₂ _∷_ (B.xor-same a) (self as)

  medial : ∀ {n} (a b c d : Bits n) → (a ⊕ b) ⊕ (c ⊕ d) ≡ (a ⊕ c) ⊕ (b ⊕ d)
  medial [] [] [] [] = refl
  medial (a ∷ as) (b ∷ bs) (c ∷ cs) (d ∷ ds) = cong₂ _∷_ (X.medial a b c d) (medial as bs cs ds)

xtime-add : ∀ a b → xtime (a ⊕ b) ≡ xtime a ⊕ xtime b
xtime-add (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []) (i ∷ j ∷ k ∷ l ∷ m ∷ n ∷ o ∷ p ∷ [])
  rewrite X.medial a i h p | X.medial c k h p | X.medial d l h p = refl

private
  scale-bit : ∀ b c a → scale (b xor c) a ≡ scale b a ⊕ scale c a
  scale-bit false c a = sym (idˡ (scale c a))
  scale-bit true false a = sym (idʳ a)
  scale-bit true true a = sym (self a)

  scale-add : ∀ b a c → scale b (a ⊕ c) ≡ scale b a ⊕ scale b c
  scale-add false _ _ = refl
  scale-add true  _ _ = refl

  addˡ : ∀ {n} (bs cs : Bits n) a → product (bs ⊕ cs) a ≡ product bs a ⊕ product cs a
  addˡ [] [] a = refl
  addˡ (b ∷ bs) (c ∷ cs) a = trans (cong₂ _⊕_ (scale-bit b c a) (addˡ bs cs (xtime a)))
    (medial (scale b a) (scale c a) (product bs (xtime a)) (product cs (xtime a)))

  addʳ : ∀ {n} (bs : Bits n) a c → product bs (a ⊕ c) ≡ product bs a ⊕ product bs c
  addʳ [] a c = refl
  addʳ (b ∷ bs) a c rewrite xtime-add a c = trans
    (cong₂ _⊕_ (scale-add b a c) (addʳ bs (xtime a) (xtime c)))
    (medial (scale b a) (scale b c) (product bs (xtime a)) (product bs (xtime c)))

  zeroˡ : ∀ n a → product (zeros n) a ≡ 0𝔽
  zeroˡ zero a = refl
  zeroˡ (suc n) a rewrite zeroˡ n (xtime a) = refl

  zeroʳ : ∀ {n} (bs : Bits n) → product bs 0𝔽 ≡ 0𝔽
  zeroʳ [] = refl
  zeroʳ (false ∷ bs) rewrite zeroʳ bs = refl
  zeroʳ (true  ∷ bs) rewrite zeroʳ bs = refl

-- Agreement on zero and the coordinate vectors determines an additive map.
linear-ext : ∀ {n} (f g : Bits n → Byte) →
  (∀ x y → f (x ⊕ y) ≡ f x ⊕ f y) → (∀ x y → g (x ⊕ y) ≡ g x ⊕ g y) →
  f (zeros n) ≡ g (zeros n) → (∀ j → f (basis j) ≡ g (basis j)) → ∀ x → f x ≡ g x
linear-ext f g lf lg z u [] = z
linear-ext f g lf lg z u (b ∷ bs) with b
... | false = tail bs
  where
  tail = linear-ext (λ v → f (false ∷ v)) (λ v → g (false ∷ v))
    (λ x y → lf (false ∷ x) (false ∷ y)) (λ x y → lg (false ∷ x) (false ∷ y)) z (λ j → u (F.suc j))
... | true =
  let a = basis F.zero
      b = false ∷ bs
      split : a ⊕ b ≡ true ∷ bs
      split = cong (true ∷_) (idˡ bs)
      tail = linear-ext (λ v → f (false ∷ v)) (λ v → g (false ∷ v))
        (λ x y → lf (false ∷ x) (false ∷ y)) (λ x y → lg (false ∷ x) (false ∷ y)) z (λ j → u (F.suc j))
  in trans (cong f (sym split)) (trans (lf a b)
     (trans (cong₂ _⊕_ (u F.zero) (tail bs)) (trans (sym (lg a b)) (cong g split))))

private
  basis-comm : ∀ (i j : F.Fin 8) → basis i ⊗ basis j ≡ basis j ⊗ basis i
  basis-comm = from-yes (FP.all? (λ i → FP.all? (λ j → (basis i ⊗ basis j) ≟ (basis j ⊗ basis i))))

mul-comm : ∀ a b → a ⊗ b ≡ b ⊗ a
mul-comm a b = linear-ext (_⊗ b) (b ⊗_) (λ x y → addˡ x y b) (addʳ b)
  (trans (zeroˡ 8 b) (sym (zeroʳ b))) column a
  where
  column : ∀ i → basis i ⊗ b ≡ b ⊗ basis i
  column i = linear-ext (basis i ⊗_) (_⊗ basis i) (addʳ (basis i)) (λ x y → addˡ x y (basis i))
    (trans (zeroʳ (basis i)) (sym (zeroˡ 8 (basis i)))) (basis-comm i) b

private
  scale-step : ∀ b a → scale b (xtime a) ≡ xtime (scale b a)
  scale-step false a = refl
  scale-step true a = refl

  stepʳ : ∀ {n} (bs : Bits n) a → product bs (xtime a) ≡ xtime (product bs a)
  stepʳ [] a = refl
  stepʳ (b ∷ bs) a = trans (cong₂ _⊕_ (scale-step b a) (stepʳ bs (xtime a)))
    (sym (xtime-add (scale b a) (product bs (xtime a))))

  stepˡ : ∀ a b → xtime a ⊗ b ≡ xtime (a ⊗ b)
  stepˡ a b = trans (mul-comm (xtime a) b) (trans (stepʳ b a) (cong xtime (mul-comm b a)))

  scale-mul : ∀ c a b → scale c a ⊗ b ≡ scale c (a ⊗ b)
  scale-mul false a b = zeroˡ 8 b
  scale-mul true a b = refl

  compose : ∀ {n} (bs : Bits n) a b → product bs a ⊗ b ≡ product bs (a ⊗ b)
  compose [] a b = zeroˡ 8 b
  compose (c ∷ bs) a b = trans (addˡ (scale c a) (product bs (xtime a)) b)
    (cong₂ _⊕_ (scale-mul c a b) (trans (compose bs (xtime a) b) (cong (product bs) (stepˡ a b))))

  oneˡ : ∀ a → 1𝔽 ⊗ a ≡ a
  oneˡ a rewrite zeroˡ 7 (xtime a) = idʳ a

ring : CommutativeRing 0ℓ 0ℓ
ring = record
  { Carrier = Byte ; _≈_ = _≡_ ; _+_ = _⊕_ ; _*_ = _⊗_ ; -_ = λ x → x ; 0# = 0𝔽 ; 1# = 1𝔽
  ; isCommutativeRing = record
    { *-comm = mul-comm ; isRing = record
      { *-cong = cong₂ _⊗_ ; *-assoc = compose ; *-identity = oneˡ , (λ a → trans (mul-comm a 1𝔽) (oneˡ a))
      ; distrib = addʳ , (λ a b c → addˡ b c a)
      ; +-isAbelianGroup = record { comm = comm ; isGroup = record
        { ⁻¹-cong = λ p → p ; inverse = self , self ; isMonoid = record
          { identity = idˡ , idʳ ; isSemigroup = record { assoc = assoc
            ; isMagma = record { isEquivalence = E.isEquivalence ; ∙-cong = cong₂ _⊕_ } } } } } } } }
