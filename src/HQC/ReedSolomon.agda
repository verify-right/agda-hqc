{-# OPTIONS --safe --without-K #-}
module HQC.ReedSolomon where

open import HQC.Byte
open import HQC.Field using (ring; inverse-law)
open import Algebra.Bundles using (CommutativeRing)
module L = CommutativeRing ring
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_; _++_; lookup; replicate; map)
open import Data.Product.Base using (_,_; _×_)
open import Data.Unit.Base using (⊤; tt)
open import Level using (lift)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_; refl; cong; cong₂; trans; sym)
import Polynomial.Newton ring as Newton
import Polynomial.Vector L.semiring as V
import Algebra.FinitePowerOrder L.*-monoid as Pow
open Newton public using (eval)
import Algebra.Properties.CommutativeSemigroup L.+-commutativeSemigroup as Add
import Algebra.Properties.CommutativeSemigroup L.*-commutativeSemigroup as Mul

-- Only one projection is needed. These traversals also stay linear on
-- eager backends that expand the stdlib splitAt/initLast pair.
last : ∀ {p} → Vec Byte (suc p) → Byte
last {p} xs = lookup xs (F.fromℕ p)

drop : ∀ {A : Set} p {k} → Vec A (p + k) → Vec A k
drop zero xs = xs
drop (suc p) (x ∷ xs) = drop p xs

-- The leading coefficient 1 is implicit in g. Remove the leading column
-- after adding a times the generator, where a is the discarded coefficient.
cancelTop : ∀ {p} → Byte → Vec Byte p → Vec Byte (suc p) → Vec Byte p
cancelTop a [] (v ∷ []) = []
cancelTop a (g ∷ gs) (v ∷ vs) = (v ⊕ (a ⊗ g)) ∷ cancelTop a gs vs

private
  singleton : ∀ a x → eval (a ∷ []) x ≡ a
  singleton a x = trans (cong (a ⊕_) (L.zeroʳ x)) (L.+-identityʳ a)

  regroup : ∀ v a g x u w →
    (v ⊕ (a ⊗ g)) ⊕ (x ⊗ (u ⊕ (a ⊗ w))) ≡ (v ⊕ (x ⊗ u)) ⊕ (a ⊗ (g ⊕ (x ⊗ w)))
  regroup v a g x u w rewrite L.distribˡ x u (a ⊗ w) | Mul.x∙yz≈y∙xz x a w
      | Add.medial v (a ⊗ g) (x ⊗ u) (a ⊗ (x ⊗ w)) | L.distribˡ a g (x ⊗ w) = refl

cancel-eval : ∀ {p} (g : Vec Byte p) (xs : Vec Byte (suc p)) x →
  eval (cancelTop (last xs) g xs) x ≡ eval xs x ⊕ (last xs ⊗ eval (g ∷ʳ 1𝔽) x)
cancel-eval [] (v ∷ []) x rewrite singleton v x | singleton 1𝔽 x | L.*-identityʳ v =
  sym (L.-‿inverseʳ v)
cancel-eval (g ∷ gs) (v ∷ vs) x =
  trans (cong (λ t → (v ⊕ (last vs ⊗ g)) ⊕ (x ⊗ t)) (cancel-eval gs vs x))
    (regroup v (last vs) g x (eval vs x) (eval (gs ∷ʳ 1𝔽) x))

step : ∀ {p} → Vec Byte p → Vec Byte (suc p) → Vec Byte p
step g xs = cancelTop (last xs) g xs

remainder : ∀ {p n} → Vec Byte p → Vec Byte n → Vec Byte p
remainder {p} g [] = replicate p 0𝔽
remainder g (a ∷ as) = step g (a ∷ remainder g as)

private
  zero-eval : ∀ p x → eval (replicate p 0𝔽) x ≡ 0𝔽
  zero-eval zero x = refl
  zero-eval (suc p) x rewrite zero-eval p x | L.zeroʳ x = refl

remainder-root : ∀ {p n} (g : Vec Byte p) (w : Vec Byte n) x → eval (g ∷ʳ 1𝔽) x ≡ 0𝔽 →
                 eval (remainder g w) x ≡ eval w x
remainder-root {p} g [] x root = zero-eval p x
remainder-root g (a ∷ as) x root =
  let xs = a ∷ remainder g as
  in trans (cancel-eval g xs x) (trans (cong (eval xs x ⊕_)
    (trans (cong (last xs ⊗_) root) (L.zeroʳ (last xs)))) (trans (L.+-identityʳ (eval xs x))
    (cong (λ b → a ⊕ (x ⊗ b)) (remainder-root g as x root))))

parity : ∀ {p k} → Vec Byte p → Vec Byte k → Vec Byte p
parity {p} g m = remainder g (replicate p 0𝔽 ++ m)

encode : ∀ {p k} → Vec Byte p → Vec Byte k → Vec Byte (p + k)
encode g m = parity g m ++ m

systematic : ∀ {p k} (g : Vec Byte p) (m : Vec Byte k) → drop p (encode g m) ≡ m
systematic g m = suffix (parity g m) m
  where
  suffix : ∀ {p k} (a : Vec Byte p) (b : Vec Byte k) → drop p (a ++ b) ≡ b
  suffix [] b = refl
  suffix (x ∷ xs) b = suffix xs b

private
  target : ∀ {p k} → Vec Byte k → Byte → Byte
  target {p} m x = (Pow._^_ x p) ⊗ eval m x

  parity-value : ∀ {p k} (g : Vec Byte p) (m : Vec Byte k) x → eval (g ∷ʳ 1𝔽) x ≡ 0𝔽 →
                 eval (parity g m) x ≡ target {p} m x
  parity-value {p} g m x root = trans (remainder-root g (replicate p 0𝔽 ++ m) x root)
    (trans (V.eval-append (replicate p 0𝔽) m x)
    (trans (cong (_⊕ target {p} m x) (zero-eval p x)) (L.+-identityˡ (target {p} m x))))

code-root : ∀ {p k} (g : Vec Byte p) (m : Vec Byte k) x → eval (g ∷ʳ 1𝔽) x ≡ 0𝔽 →
            eval (encode g m) x ≡ 0𝔽
code-root {p} g m x root = trans (V.eval-append (parity g m) m x)
  (trans (cong (_⊕ target {p} m x) (parity-value g m x root)) (L.-‿inverseʳ (target {p} m x)))

-- Interpolation characterizes the actual parity coefficients uniquely.
parity-interpolation : ∀ {p k} (g nodes : Vec Byte p) (units : Newton.Units nodes)
  (roots : ∀ i → eval (g ∷ʳ 1𝔽) (lookup nodes i) ≡ 0𝔽) (m : Vec Byte k) i →
  lookup (Newton.interpolate nodes units (λ j → target {p} m (lookup nodes j))) i ≡ lookup (parity g m) i
parity-interpolation {p} g nodes units roots m = Newton.recover nodes units
  (λ j → target {p} m (lookup nodes j)) (parity g m) (λ j → sym (parity-value g m (lookup nodes j) (roots j)))

-- Build the inverse witnesses required by Quest 26's Newton implementation
-- once the node differences have been checked.
open import HQC.Field public using (Distinct; distinct?)

units : ∀ {n} (rs : Vec Byte n) → Distinct rs → Newton.Units rs
units [] h = lift tt
units (r ∷ rs) (nz , rest) = (λ i → inverse (lookup rs i ⊕ r) , inverse-law (lookup rs i ⊕ r) (nz i)) , units rs rest

infixl 6 _⊞_
_⊞_ : ∀ {n} → Vec Byte n → Vec Byte n → Vec Byte n
_⊞_ = Data.Vec.Base.zipWith _⊕_

eval-add : ∀ {n} (u v : Vec Byte n) x → eval (u ⊞ v) x ≡ eval u x ⊕ eval v x
eval-add [] [] x = refl
eval-add (a ∷ u) (b ∷ v) x rewrite eval-add u v x | L.distribˡ x (eval u x) (eval v x) =
  Add.medial a b (x ⊗ eval u x) (x ⊗ eval v x)

