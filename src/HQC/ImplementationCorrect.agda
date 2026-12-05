{-# OPTIONS --safe --without-K #-}
import Data.Nat.Base
-- The executable product of `HQC.Implementation` agrees with the
-- specification `Sparse.multiplyAt` (and so, by `Sparse.indexed-product`,
-- with the ring product of `Sparse.multiply`):
--   multiply-spec: coordinate i of `multiply n ts v` is multiplyAt ts v i
-- for every word v of length n and every i < n.
-- Coordinates are read with `at` (false beyond the end).
module HQC.ImplementationCorrect (predN : Data.Nat.Base.ℕ) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _<_; _≤_; z≤n; s≤s)
open import Relation.Nullary.Decidable using (yes; no)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (_%_; m<n⇒m%n≡m; [m+n]%n≡m%n)
open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import HQC.Implementation using (Seq; []; _∷_; _++_; take; drop; xorBits; zeros; rotate; multiply)
import HQC.Sparse predN as S
open Relation.Binary.PropositionalEquality.≡-Reasoning
import Relation.Binary.PropositionalEquality

private
  n = suc predN

------------------------------------------------------------------------
-- Coordinates and lengths.

at : Seq Bool → ℕ → Bool
at [] i = false
at (x ∷ xs) zero = x
at (x ∷ xs) (suc i) = at xs i

length : ∀ {A : Set} → Seq A → ℕ
length [] = 0
length (x ∷ xs) = suc (length xs)

at-zeros : ∀ m i → at (zeros m) i ≡ false
at-zeros zero i = refl
at-zeros (suc m) zero = refl
at-zeros (suc m) (suc i) = at-zeros m i

length-zeros : ∀ m → length (zeros m) ≡ m
length-zeros zero = refl
length-zeros (suc m) = cong suc (length-zeros m)

at-xor : ∀ a b → length a ≡ length b → ∀ i → at (xorBits a b) i ≡ at a i xor at b i
at-xor [] [] _ i = refl
at-xor (x ∷ a) (y ∷ b) e zero = refl
at-xor (x ∷ a) (y ∷ b) e (suc i) = at-xor a b (NP.suc-injective e) i

length-xor : ∀ a b → length a ≡ length b → length (xorBits a b) ≡ length a
length-xor [] [] _ = refl
length-xor (x ∷ a) (y ∷ b) e = cong suc (length-xor a b (NP.suc-injective e))

at-++ˡ : ∀ xs ys i → i < length xs → at (xs ++ ys) i ≡ at xs i
at-++ˡ (x ∷ xs) ys zero _ = refl
at-++ˡ (x ∷ xs) ys (suc i) (s≤s lt) = at-++ˡ xs ys i lt

at-++ʳ : ∀ xs ys i → at (xs ++ ys) (length xs + i) ≡ at ys i
at-++ʳ [] ys i = refl
at-++ʳ (x ∷ xs) ys i = at-++ʳ xs ys i

length-++ : ∀ {A : Set} (xs ys : Seq A) → length (xs ++ ys) ≡ length xs + length ys
length-++ [] ys = refl
length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

at-drop : ∀ k xs i → at (drop k xs) i ≡ at xs (k + i)
at-drop zero xs i = refl
at-drop (suc k) [] i = refl
at-drop (suc k) (x ∷ xs) i = at-drop k xs i

at-take : ∀ k xs i → i < k → at (take k xs) i ≡ at xs i
at-take (suc k) [] i _ = refl
at-take (suc k) (x ∷ xs) zero _ = refl
at-take (suc k) (x ∷ xs) (suc i) (s≤s lt) = at-take k xs i lt

length-drop : ∀ {A : Set} k (xs : Seq A) → length (drop k xs) ≡ length xs ∸ k
length-drop zero xs = refl
length-drop (suc k) [] = refl
length-drop (suc k) (x ∷ xs) = length-drop k xs

length-take : ∀ {A : Set} k (xs : Seq A) → k ≤ length xs → length (take k xs) ≡ k
length-take zero xs _ = refl
length-take (suc k) (x ∷ xs) (s≤s le) = cong suc (length-take k xs le)

------------------------------------------------------------------------
-- Rotation.

length-rotate : ∀ k v → k ≤ length v → length (rotate k v) ≡ length v
length-rotate k v le = trans (length-++ (drop k v) (take k v))
  (trans (cong₂ _+_ (length-drop k v) (length-take k v le)) (NP.m∸n+n≡m le))

-- Coordinate i of rotate k v is v((k + i) mod n).
at-rotate : ∀ k v → length v ≡ n → k ≤ n → ∀ i → i < n → at (rotate k v) i ≡ at v ((k + i) % n)
at-rotate k v len k≤n i i<n with k + i NP.<? n
... | yes lt = begin
  at (drop k v ++ take k v) i  ≡⟨ at-++ˡ (drop k v) (take k v) i (subst (i <_) (sym dropped) i<n−k) ⟩
  at (drop k v) i              ≡⟨ at-drop k v i ⟩
  at v (k + i)                 ≡⟨ cong (at v) (sym (m<n⇒m%n≡m lt)) ⟩
  at v ((k + i) % n)           ∎
  where
  dropped : length (drop k v) ≡ n ∸ k
  dropped = trans (length-drop k v) (cong (_∸ k) len)
  i<n−k : i < n ∸ k
  i<n−k = NP.+-cancelˡ-< k i (n ∸ k) (subst (k + i <_) (sym (NP.m+[n∸m]≡n k≤n)) lt)
... | no ¬lt = begin
  at (drop k v ++ take k v) i                       ≡⟨ cong (at (drop k v ++ take k v)) split ⟩
  at (drop k v ++ take k v) (length (drop k v) + j) ≡⟨ at-++ʳ (drop k v) (take k v) j ⟩
  at (take k v) j                                   ≡⟨ at-take k v j j<k ⟩
  at v j                                            ≡⟨ cong (at v) (sym (m<n⇒m%n≡m (NP.<-≤-trans j<k k≤n))) ⟩
  at v (j % n)                                      ≡⟨ cong (at v) (sym ([m+n]%n≡m%n j n)) ⟩
  at v ((j + n) % n)                                ≡⟨ cong (λ x → at v (x % n)) (trans (NP.+-comm j n) (NP.m+[n∸m]≡n n≤k+i)) ⟩
  at v ((k + i) % n)                                ∎
  where
  n≤k+i : n ≤ k + i
  n≤k+i = NP.≮⇒≥ ¬lt
  j = k + i ∸ n
  -- k + ((n − k) + j) = n + j = k + i, so i = (n − k) + j.
  i≡ : i ≡ (n ∸ k) + j
  i≡ = NP.+-cancelˡ-≡ k i ((n ∸ k) + j) (sym (trans (sym (NP.+-assoc k (n ∸ k) j))
         (trans (cong (_+ j) (NP.m+[n∸m]≡n k≤n)) (NP.m+[n∸m]≡n n≤k+i))))
  split : i ≡ length (drop k v) + j
  split = trans i≡ (cong (_+ j) (sym (trans (length-drop k v) (cong (_∸ k) len))))
  j<k : j < k
  j<k = NP.+-cancelʳ-< n j k (subst (_< k + n) (sym (NP.m∸n+n≡m n≤k+i)) (NP.+-monoʳ-< k i<n))

------------------------------------------------------------------------
-- The product.

length-multiply : ∀ ts v → length v ≡ n → length (multiply n ts v) ≡ n
length-multiply [] v len = length-zeros n
length-multiply (t ∷ ts) v len =
  trans (length-xor (rotate (n ∸ t) v) (multiply n ts v) same) (trans (length-rotate (n ∸ t) v le) len)
  where
  le = subst (n ∸ t ≤_) (sym len) (NP.m∸n≤m n t)
  same = trans (length-rotate (n ∸ t) v le) (trans len (sym (length-multiply ts v len)))

multiply-spec : ∀ ts v → length v ≡ n → ∀ i → i < n → at (multiply n ts v) i ≡ S.multiplyAt ts (at v) i
multiply-spec [] v len i _ = at-zeros n i
multiply-spec (t ∷ ts) v len i i<n = trans
  (at-xor (rotate (n ∸ t) v) (multiply n ts v)
     (trans (length-rotate (n ∸ t) v (subst (n ∸ t ≤_) (sym len) (NP.m∸n≤m n t))) (trans len (sym (length-multiply ts v len)))) i)
  (cong₂ _xor_ (at-rotate (n ∸ t) v len (NP.m∸n≤m n t) i i<n) (multiply-spec ts v len i i<n))
