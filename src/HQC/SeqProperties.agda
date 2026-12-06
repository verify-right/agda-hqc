{-# OPTIONS --safe --without-K #-}
-- Coordinates (`at`, false beyond the end) and lengths of the sequences
-- of `HQC.Implementation`, and how the list operations act on them.
module HQC.SeqProperties where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import HQC.Implementation using (Seq; []; _∷_; _++_; take; drop; xorBits; zeros; rotate)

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

length-rotate : ∀ k v → k ≤ length v → length (rotate k v) ≡ length v
length-rotate k v le = trans (length-++ (drop k v) (take k v))
  (trans (cong₂ _+_ (length-drop k v) (length-take k v le)) (NP.m∸n+n≡m le))

