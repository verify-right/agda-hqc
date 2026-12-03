{-# OPTIONS --safe --without-K #-}
module HQC.Walsh where

open import HQC.ReedMuller
open import Data.Bool.Base using (false; true)
open import Data.Integer.Base using (ℤ; +_; _-_)
import Data.Integer.Properties as Z
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong₂; sym)

-- Positive signed score chooses constant one. Natural counts keep the
-- nearest-codeword proof in the Hamming metric.
signed : Costs → ℤ
signed (a , b) = (+ a) - (+ b)

-- The radix-2 butterfly with twiddle factor z.
forward : ℤ → ℤ × ℤ → ℤ × ℤ
forward z (a , b) = (a Data.Integer.Base.+ z Data.Integer.Base.* b , a - z Data.Integer.Base.* b)

private
  plusLaw : ∀ a b c d → ((a Data.Integer.Base.+ c) - (b Data.Integer.Base.+ d)) ≡
                         ((a - b) Data.Integer.Base.+ (c - d))
  plusLaw = solve 4 (λ a b c d → (a :+ c) :- (b :+ d) := (a :- b) :+ (c :- d)) refl

  minusLaw : ∀ a b c d → ((a Data.Integer.Base.+ d) - (b Data.Integer.Base.+ c)) ≡ ((a - b) - (c - d))
  minusLaw = solve 4 (λ a b c d → (a :+ d) :- (b :+ c) := (a :- b) :- (c :- d)) refl

walsh-butterfly : ∀ a b →
  (signed (combine false a b) , signed (combine true a b)) ≡ forward (+ 1) (signed a , signed b)
walsh-butterfly (a , b) (c , d) rewrite Z.*-identityˡ (signed (c , d)) =
  cong₂ _,_ (plusLaw (+ a) (+ b) (+ c) (+ d)) (minusLaw (+ a) (+ b) (+ c) (+ d))

------------------------------------------------------------------------
-- The whole cost recursion is the Walsh–Hadamard transform.

open import Data.Bool.Base using (Bool; not; _xor_; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (proj₁; proj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (trans; cong)

-- The fast transform: d stages of butterflies.
transform : ∀ {d} → Cube ℤ d → Cube ℤ d
transform (leaf a) = leaf a
transform (fork l r) = fork (zip Data.Integer.Base._+_ (transform l) (transform r)) (zip _-_ (transform l) (transform r))

-- The defining sum: Σₓ (−1)^(s·x) c(x) over x ∈ 𝔽₂ᵈ.
dot : ∀ {d} → Vec Bool d → Vec Bool d → Bool
dot [] [] = false
dot (a ∷ s) (false ∷ x) = dot s x
dot (a ∷ s) (true ∷ x) = a xor dot s x

sign : Bool → ℤ → ℤ
sign b v = if b then Data.Integer.Base.- v else v

total : ∀ d → (Vec Bool d → ℤ) → ℤ
total zero f = f []
total (suc d) f = total d (f ∘ (false ∷_)) Data.Integer.Base.+ total d (f ∘ (true ∷_))

private
  total-neg : ∀ d f → total d (λ x → Data.Integer.Base.- f x) ≡ Data.Integer.Base.- total d f
  total-neg zero f = refl
  total-neg (suc d) f = trans (cong₂ Data.Integer.Base._+_ (total-neg d _) (total-neg d _))
    (sym (Z.neg-distrib-+ (total d (f ∘ (false ∷_))) (total d (f ∘ (true ∷_)))))

  sign-not : ∀ b v → sign (not b) v ≡ Data.Integer.Base.- sign b v
  sign-not false v = refl
  sign-not true v = sym (Z.neg-involutive v)

  total-cong : ∀ d {f g} → (∀ x → f x ≡ g x) → total d f ≡ total d g
  total-cong zero f≡g = f≡g []
  total-cong (suc d) f≡g = cong₂ Data.Integer.Base._+_ (total-cong d (f≡g ∘ (false ∷_))) (total-cong d (f≡g ∘ (true ∷_)))

walsh-hadamard : ∀ {d} (c : Cube ℤ d) s → at (transform c) s ≡ total d (λ x → sign (dot s x) (at c x))
walsh-hadamard (leaf a) [] = refl
walsh-hadamard {suc d} (fork l r) (false ∷ s) rewrite at-zip Data.Integer.Base._+_ (transform l) (transform r) s =
  cong₂ Data.Integer.Base._+_ (walsh-hadamard l s) (walsh-hadamard r s)
walsh-hadamard {suc d} (fork l r) (true ∷ s) rewrite at-zip _-_ (transform l) (transform r) s =
  cong₂ Data.Integer.Base._+_ (walsh-hadamard l s)
    (trans (cong Data.Integer.Base.-_ (walsh-hadamard r s)) (trans (sym (total-neg d _)) (total-cong d (λ x → sym (sign-not (dot s x) (at r x))))))

-- Leaves of a block as signed counts: ones minus zeros of each coordinate.
leaves : ∀ {d r} → Block d r → Cube ℤ d
leaves (leaf as) = leaf (signed (errors as false , errors as true))
leaves (fork l r) = fork (leaves l) (leaves r)

-- `walsh-butterfly`, read pointwise, at every stage.
spectrum-transform : ∀ {d r} (w : Block d r) s → signed (at (spectrum w) s) ≡ at (transform (leaves w)) s
spectrum-transform (leaf as) [] = refl
spectrum-transform (fork l r) (false ∷ s)
  rewrite at-zip (combine false) (spectrum l) (spectrum r) s | at-zip Data.Integer.Base._+_ (transform (leaves l)) (transform (leaves r)) s =
  trans (cong proj₁ (walsh-butterfly (at (spectrum l) s) (at (spectrum r) s)))
    (cong₂ Data.Integer.Base._+_ (spectrum-transform l s)
      (trans (Z.*-identityˡ _) (spectrum-transform r s)))
spectrum-transform (fork l r) (true ∷ s)
  rewrite at-zip (combine true) (spectrum l) (spectrum r) s | at-zip _-_ (transform (leaves l)) (transform (leaves r)) s =
  trans (cong proj₂ (walsh-butterfly (at (spectrum l) s) (at (spectrum r) s)))
    (cong₂ _-_ (spectrum-transform l s)
      (trans (Z.*-identityˡ _) (spectrum-transform r s)))
