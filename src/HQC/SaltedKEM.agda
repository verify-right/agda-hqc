{-# OPTIONS --safe --cubical-compatible #-}
module HQC.SaltedKEM where

open import Data.Bool.Base using (Bool; true; if_then_else_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- Deterministic internal encapsulation. The caller supplies the sampled
-- message and salt. The shared digest binds both hash invocations to the key.
module Transform {Seed PK SK Message Salt Key Coins Digest Cipher : Set}
  (expand : Seed → PK × SK × Message) (hash : PK → Digest)
  (derive : Digest → Message → Salt → Key × Coins)
  (reject : Digest → Message → Cipher × Salt → Key)
  (encrypt : PK → Message → Coins → Cipher) (decrypt : SK → Cipher → Message)
  (equal : Cipher → Cipher → Bool) (same : ∀ c → equal c c ≡ true) where

  encaps : PK → Message → Salt → Key × (Cipher × Salt)
  encaps pk m salt = proj₁ kout , (encrypt pk m (proj₂ kout) , salt)
    where kout = derive (hash pk) m salt

  decaps : Seed → Cipher × Salt → Key
  decaps seed ct = if equal c (encrypt pk m′ (proj₂ kout))
                   then proj₁ kout else reject (hash pk) σ ct
    where
    keys = expand seed
    pk = proj₁ keys
    sk = proj₁ (proj₂ keys)
    σ = proj₂ (proj₂ keys)
    c = proj₁ ct
    salt = proj₂ ct
    m′ = decrypt sk c
    kout = derive (hash pk) m′ salt

  honest : ∀ seed m salt →
    let pk , sk , σ = expand seed
        key , ct = encaps pk m salt
    in decrypt sk (proj₁ ct) ≡ m → decaps seed ct ≡ key
  honest seed m salt roundtrip rewrite roundtrip | same (encrypt (proj₁ (expand seed)) m (proj₂ (derive (hash (proj₁ (expand seed))) m salt))) = refl
