{-# OPTIONS --safe --without-K #-}
-- Byte serialization of HQC vectors, as in the reference implementation.
--
-- The reference stores a vector of n bits in 64-bit limbs and copies them
-- with memcpy (`parsing.c`: `hqc_c_kem_to_string`, `hqc_ek_pke_to_string`).
-- On a little-endian machine, bit i lands in byte ⌊i/8⌋ at position i mod 8;
-- the last byte is padded with p = 8k − n zero bits. A `Byte` lists its bits
-- from the least significant (`HQC.Byte.basis zero` is 1).
--
-- * `parse-serialize`: parsing a serialized vector returns it.
-- * `serialize-parse`: serializing a parsed byte string returns it exactly
--   when its padding bits are zero (`Canonical`).
-- * `kem-ciphertext`: the ciphertext string u ‖ v ‖ salt splits back into
--   its three parts.
module HQC.Serialization where

open import Data.Bool.Base using (Bool; false)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; take; drop; splitAt; tabulate; lookup; replicate)
import Data.Vec.Properties as VP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import HQC.Byte using (Bits; Byte)
open import Coding.Binary using (Word)

take-++ : ∀ {A : Set} m {n} (xs : Vec A m) (ys : Vec A n) → take m (xs ++ ys) ≡ xs
take-++ zero [] ys = refl
take-++ (suc m) (x ∷ xs) ys = cong (x ∷_) (take-++ m xs ys)

drop-++ : ∀ {A : Set} m {n} (xs : Vec A m) (ys : Vec A n) → drop m (xs ++ ys) ≡ ys
drop-++ zero [] ys = refl
drop-++ (suc m) (x ∷ xs) ys = drop-++ m xs ys

-- 8k bits ↔ k bytes.
pack : ∀ k → Bits (k * 8) → Vec Byte k
pack zero [] = []
pack (suc k) bs = take 8 bs ∷ pack k (drop 8 bs)

unpack : ∀ {k} → Vec Byte k → Bits (k * 8)
unpack [] = []
unpack (b ∷ bs) = b ++ unpack bs

unpack-pack : ∀ k (bs : Bits (k * 8)) → unpack (pack k bs) ≡ bs
unpack-pack zero [] = refl
unpack-pack (suc k) bs = trans (cong (take 8 bs ++_) (unpack-pack k (drop 8 bs))) (VP.take++drop≡id 8 bs)

pack-unpack : ∀ {k} (bs : Vec Byte k) → pack k (unpack bs) ≡ bs
pack-unpack [] = refl
pack-unpack (b ∷ bs) = cong₂ _∷_ (take-++ 8 b (unpack bs)) (trans (cong (pack _) (drop-++ 8 b (unpack bs))) (pack-unpack bs))

-- n bits plus p padding bits fill k bytes.
module Layout (n p k : ℕ) (fits : n + p ≡ k * 8) where

  serialize : Word n → Vec Byte k
  serialize w = pack k (subst Bits fits (tabulate w ++ replicate p false))

  parse : Vec Byte k → Word n
  parse bs = lookup (take n (subst Bits (sym fits) (unpack bs)))

  padding : Vec Byte k → Bits p
  padding bs = drop n (subst Bits (sym fits) (unpack bs))

  Canonical : Vec Byte k → Set
  Canonical bs = padding bs ≡ replicate p false

  private
    subst-inv : ∀ {a b} (e : a ≡ b) (xs : Bits a) → subst Bits (sym e) (subst Bits e xs) ≡ xs
    subst-inv refl xs = refl
    subst-inv′ : ∀ {a b} (e : a ≡ b) (xs : Bits b) → subst Bits e (subst Bits (sym e) xs) ≡ xs
    subst-inv′ refl xs = refl

  unpacked : ∀ w → subst Bits (sym fits) (unpack (serialize w)) ≡ tabulate w ++ replicate p false
  unpacked w = trans (cong (subst Bits (sym fits)) (unpack-pack k _)) (subst-inv fits _)

  parse-serialize : ∀ w i → parse (serialize w) i ≡ w i
  parse-serialize w i = trans (cong (λ xs → lookup (take n xs) i) (unpacked w))
    (trans (cong (λ xs → lookup xs i) (take-++ n (tabulate w) (replicate p false))) (VP.lookup∘tabulate w i))

  serialize-parse : ∀ bs → Canonical bs → serialize (parse bs) ≡ bs
  serialize-parse bs canonical = begin
    pack k (subst Bits fits (tabulate (parse bs) ++ replicate p false))
      ≡⟨ cong (λ z → pack k (subst Bits fits (z ++ replicate p false))) (VP.tabulate∘lookup (take n xs)) ⟩
    pack k (subst Bits fits (take n xs ++ replicate p false))
      ≡⟨ cong (λ z → pack k (subst Bits fits (take n xs ++ z))) (sym canonical) ⟩
    pack k (subst Bits fits (take n xs ++ drop n xs))
      ≡⟨ cong (λ z → pack k (subst Bits fits z)) (VP.take++drop≡id n xs) ⟩
    pack k (subst Bits fits xs)
      ≡⟨ cong (pack k) (subst-inv′ fits (unpack bs)) ⟩
    pack k (unpack bs)
      ≡⟨ pack-unpack bs ⟩
    bs ∎
    where
    open Relation.Binary.PropositionalEquality.≡-Reasoning
    import Relation.Binary.PropositionalEquality
    xs = subst Bits (sym fits) (unpack bs)

-- u ‖ v ‖ salt (`hqc_c_kem_to_string` / `hqc_c_kem_from_string`).
kem-ciphertext : ∀ {a b c} (u : Vec Byte a) (v : Vec Byte b) (salt : Vec Byte c) →
  let rest = drop a (u ++ v ++ salt) in
  take a (u ++ v ++ salt) ≡ u × take b rest ≡ v × drop b rest ≡ salt
kem-ciphertext {a} {b} u v salt =
  take-++ a u (v ++ salt) ,
  trans (cong (take b) (drop-++ a u (v ++ salt))) (take-++ b v salt) ,
  trans (cong (drop b) (drop-++ a u (v ++ salt))) (drop-++ b v salt)

-- HQC-1: n = 17669 bits in 2209 bytes (3 padding bits); v has n₁n₂ = 17664 bits, 2208 bytes.
module HQC1-u = Layout 17669 3 2209 refl
module HQC1-v = Layout 17664 0 2208 refl
