{-# OPTIONS --safe --without-K #-}
import Data.Nat.Base
-- The executable product of `HQC.Implementation` agrees with the
-- specification `Sparse.multiplyAt` (and so, by `Sparse.indexed-product`,
-- with the ring product of `Sparse.multiply`):
--   multiply-spec: coordinate i of `multiply n ts v` is multiplyAt ts v i
-- for every word v of length n and every i < n.
-- Coordinates are read with `SeqProperties.at` (false beyond the end).
module HQC.ImplementationCorrect (predN : Data.Nat.Base.ℕ) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _<_; _≤_; z≤n; s≤s)
open import Relation.Nullary.Decidable using (yes; no)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (_%_; m<n⇒m%n≡m; [m+n]%n≡m%n)
open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import HQC.Implementation using (Seq; []; _∷_; _++_; take; drop; xorBits; zeros; rotate; multiply)
open import HQC.SeqProperties
import HQC.Sparse predN as S
open Relation.Binary.PropositionalEquality.≡-Reasoning
import Relation.Binary.PropositionalEquality

private
  n = suc predN

------------------------------------------------------------------------
-- Rotation.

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
