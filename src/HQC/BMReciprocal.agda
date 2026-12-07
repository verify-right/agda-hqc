{-# OPTIONS --safe --without-K #-}
module HQC.BMReciprocal where

open import HQC.Byte
open import HQC.Field using (inverse-law)
open import HQC.BMRecurrence using (reciprocal)
open import HQC.Moments using (_^_)
import HQC.ReedSolomon as RS
private module R = RS.L
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)

last-term : ℕ → Byte → Byte → Byte
last-term zero a x = a
last-term (suc s) a x = x ⊗ last-term s a x

eval-snoc : ∀ {s} (p : Vec Byte s) a x → RS.eval (p ∷ʳ a) x ≡ RS.eval p x ⊕ last-term s a x
eval-snoc [] a x rewrite R.zeroʳ x | R.+-identityʳ a | R.+-identityˡ a = refl
eval-snoc {suc s} (b ∷ p) a x rewrite eval-snoc p a x | R.distribˡ x (RS.eval p x) (last-term s a x) = sym (R.+-assoc b _ _)


private
  open import Algebra.Solver.Ring.NaturalCoefficients.Default R.commutativeSemiring
    using (solve; _:+_; _:*_; _:=_)

  term-power : ∀ n a x → last-term n a x ≡ (x ^ n) ⊗ a
  term-power zero a x = sym (R.*-identityˡ a)
  term-power (suc n) a x rewrite term-power n a x = sym (R.*-assoc x (x ^ n) a)

  algebra : ∀ x u a v z → x ⊗ v ≡ 1𝔽 →
    (u ⊗ z) ⊕ ((x ⊗ u) ⊗ a) ≡ (x ⊗ u) ⊗ (a ⊕ (v ⊗ z))
  algebra x u a v z inv = trans (R.+-comm (u ⊗ z) ((x ⊗ u) ⊗ a))
    (trans (cong (((x ⊗ u) ⊗ a) ⊕_) (sym (R.*-identityˡ (u ⊗ z))))
      (trans (cong (λ w → ((x ⊗ u) ⊗ a) ⊕ (w ⊗ (u ⊗ z))) (sym inv))
        (sym (solve 5 (λ x u a v z → (x :* u) :* (a :+ (v :* z)) :=
          ((x :* u) :* a) :+ ((x :* v) :* (u :* z))) refl x u a v z))))

reciprocal-eval : ∀ {n} (p : Vec Byte (suc n)) x → x ≢ 0𝔽 →
  RS.eval (reciprocal p) x ≡ (x ^ n) ⊗ RS.eval p (inverse x)
reciprocal-eval {zero} (a ∷ []) x nz
  rewrite R.zeroʳ x | R.+-identityʳ a | R.zeroʳ (inverse x) | R.+-identityʳ a | R.*-identityˡ a = refl
reciprocal-eval {suc n} (a ∷ b ∷ p) x nz
  rewrite eval-snoc (reciprocal (b ∷ p)) a x
        | reciprocal-eval (b ∷ p) x nz
        | term-power (suc n) a x =
  algebra x (x ^ n) a (inverse x) (RS.eval (b ∷ p) (inverse x)) (inverse-law x nz)

reciprocal-snoc : ∀ {n} (p : Vec Byte n) a → reciprocal (p ∷ʳ a) ≡ a ∷ reciprocal p
reciprocal-snoc [] a = refl
reciprocal-snoc (b ∷ p) a rewrite reciprocal-snoc p a = refl

reciprocal-involutive : ∀ {n} (p : Vec Byte n) → reciprocal (reciprocal p) ≡ p
reciprocal-involutive [] = refl
reciprocal-involutive (a ∷ p) rewrite reciprocal-snoc (reciprocal p) a | reciprocal-involutive p = refl

private
  head-snoc : ∀ {n} (p : Vec Byte (suc n)) a → Data.Vec.Base.head (p ∷ʳ a) ≡ Data.Vec.Base.head p
  head-snoc (b ∷ p) a = refl

head-reciprocal : ∀ {n} (p : Vec Byte (suc n)) → Data.Vec.Base.head (reciprocal p) ≡ RS.last p
head-reciprocal (a ∷ []) = refl
head-reciprocal (a ∷ b ∷ p) = trans (head-snoc (reciprocal (b ∷ p)) a) (head-reciprocal (b ∷ p))
