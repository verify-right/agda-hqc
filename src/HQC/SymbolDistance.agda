{-# OPTIONS --safe --without-K #-}
module HQC.SymbolDistance where

open import HQC.Byte
open import HQC.Field using (ring; Distinct; xor-zero)
open import HQC.Moments using (_^_; weight; moment; positive-sparse-zero)
import HQC.ReedSolomon as RS
import HQC.SyndromeDecoder as S
import Algebra.Bundles as A
private module R = A.CommutativeRing ring
import Algebra.Properties.CommutativeSemigroup R.*-commutativeSemigroup as Mul
import Algebra.Properties.CommutativeSemigroup R.+-commutativeSemigroup as Add
import Algebra.Properties.CommutativeMonoid.Mult R.*-commutativeMonoid as M
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as N
import Algebra.Properties.CommutativeSemigroup N.+-commutativeSemigroup as Plus
open import Data.Fin.Base as F using (Fin)
import Data.Fin.Properties as FP
open import Data.Vec.Base as V using (Vec; []; _∷_; zipWith; replicate; lookup)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; trans; sym; subst)

open RS public using (_⊞_; eval-add)

moment-horner : ∀ {n} (w : Vec Byte n) b j →
  moment (S.powers n b) w j ≡ (b ^ j) ⊗ RS.eval w (α ^ j)
moment-horner [] b j = sym (R.zeroʳ (b ^ j))
moment-horner (a ∷ w) b j rewrite moment-horner w (α ⊗ b) j | M.×-distrib-+ α b j
  | R.*-comm (α ^ j) (b ^ j) | R.*-assoc (b ^ j) (α ^ j) (RS.eval w (α ^ j))
  | R.*-comm a (b ^ j) = sym (R.distribˡ (b ^ j) a ((α ^ j) ⊗ RS.eval w (α ^ j)))

orbit-at : ∀ {n} x b (i : Fin n) → lookup (S.orbit n x b) i ≡ (x ^ F.toℕ i) ⊗ b
orbit-at x b F.zero = sym (R.*-identityˡ b)
orbit-at x b (F.suc i) = trans (orbit-at x (x ⊗ b) i) (Mul.x∙yz≈yx∙z (x ^ F.toℕ i) x b)

root-at : ∀ {p} j (lt : j < p) → lookup (S.powers p α) (F.fromℕ< lt) ≡ α ^ suc j
root-at j lt = trans (orbit-at α α (F.fromℕ< lt)) (trans
  (cong (λ k → (α ^ k) ⊗ α) (FP.toℕ-fromℕ< lt)) (R.*-comm (α ^ j) α))

one-power : ∀ j → 1𝔽 ^ j ≡ 1𝔽
one-power zero = refl
one-power (suc j) = trans (R.*-identityˡ (1𝔽 ^ j)) (one-power j)


-- This form also applies to a difference of two received words with
-- identical syndromes, independently of how either word was produced.
zero-checks : ∀ {n} (w : Vec Byte n) p → Distinct (S.powers n 1𝔽) →
  (∀ i → lookup (S.powers n 1𝔽) i ≢ 0𝔽) → weight w ≤ p →
  (∀ i → RS.eval w (lookup (S.powers p α) i) ≡ 0𝔽) → w ≡ replicate n 0𝔽
zero-checks {n} w p ds nz bound van = positive-sparse-zero (S.powers n 1𝔽) w ds nz p bound
  (λ j lt → trans (moment-horner w 1𝔽 (suc j))
    (trans (cong₂ _⊗_ (one-power (suc j))
      (trans (cong (RS.eval w) (sym (root-at j lt))) (van (F.fromℕ< lt)))) refl))

miss : Byte → Byte → ℕ
miss a b with a ≟ b
... | yes _ = 0
... | no  _ = 1

distance : ∀ {n} → Vec Byte n → Vec Byte n → ℕ
distance [] [] = 0
distance (a ∷ as) (b ∷ bs) = miss a b + distance as bs

wt-diff : ∀ {n} (u v : Vec Byte n) → weight (u ⊞ v) ≡ distance u v
wt-diff [] [] = refl
wt-diff (a ∷ u) (b ∷ v) with a ≟ b | (a ⊕ b) ≟ 0𝔽
... | yes _ | yes _ = wt-diff u v
... | yes refl | no neq = ⊥-elim (neq (R.-‿inverseʳ a))
... | no neq | yes eq = ⊥-elim (neq (xor-zero a b eq))
... | no _ | no _ = cong suc (wt-diff u v)

private
  diff-zero : ∀ {n} (u v : Vec Byte n) → u ⊞ v ≡ replicate n 0𝔽 → u ≡ v
  diff-zero [] [] eq = refl
  diff-zero (a ∷ u) (b ∷ v) eq = cong₂ _∷_ (xor-zero a b (cong V.head eq)) (diff-zero u v (cong V.tail eq))

  miss-triangle : ∀ a b c → miss a b ≤ miss c a + miss c b
  miss-triangle a b c with a ≟ b | c ≟ a | c ≟ b
  ... | yes _ | _ | _ = z≤n
  ... | no neq | yes ca | yes cb = ⊥-elim (neq (trans (sym ca) cb))
  ... | no _ | yes _ | no _ = s≤s z≤n
  ... | no _ | no _ | yes _ = s≤s z≤n
  ... | no _ | no _ | no _ = s≤s z≤n

triangle : ∀ {n} (u v w : Vec Byte n) → distance u v ≤ distance w u + distance w v
triangle [] [] [] = z≤n
triangle (a ∷ u) (b ∷ v) (c ∷ w) = subst (miss a b + distance u v ≤_)
  (Plus.medial (miss c a) (miss c b) (distance w u) (distance w v))
  (N.+-mono-≤ (miss-triangle a b c) (triangle u v w))

module Code (t k : ℕ) where
  open S.Code t k using (n; p; roots; decode)
  module Geometry (ds : Distinct (S.powers n 1𝔽)) (nz : ∀ i → lookup (S.powers n 1𝔽) i ≢ 0𝔽)
    (g : Vec Byte p) (root : ∀ i → RS.eval (g V.∷ʳ 1𝔽) (lookup roots i) ≡ 0𝔽) where

    close-codewords : ∀ (a b : Vec Byte k) → distance (RS.encode g a) (RS.encode g b) ≤ p → a ≡ b
    close-codewords a b bound = trans (sym (RS.systematic g a))
      (trans (cong (RS.drop p) (diff-zero u v (zero-checks (u ⊞ v) p ds nz
        (subst (_≤ p) (sym (wt-diff u v)) bound) van))) (RS.systematic g b))
      where
      u = RS.encode g a
      v = RS.encode g b
      van : ∀ i → RS.eval (u ⊞ v) (lookup roots i) ≡ 0𝔽
      van i = trans (eval-add u v (lookup roots i)) (trans (cong₂ _⊕_
        (RS.code-root g a (lookup roots i) (root i)) (RS.code-root g b (lookup roots i) (root i))) refl)

    unique : ∀ w (a b : Vec Byte k) → distance w (RS.encode g a) ≤ t → distance w (RS.encode g b) ≤ t → a ≡ b
    unique w a b ha hb = close-codewords a b (N.≤-trans (triangle (RS.encode g a) (RS.encode g b) w) (N.+-mono-≤ ha hb))

    certified : ∀ w m → distance w (RS.encode g (decode w)) ≤ t → distance w (RS.encode g m) ≤ t → decode w ≡ m
    certified w m = unique w (decode w) m
