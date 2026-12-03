{-# OPTIONS --safe --without-K #-}
-- The salted HQC transform as an instance of agda-math's KEM interface.
-- The coins are the sampled message and salt; the secret key is the seed.
-- PKE round-trip correctness at the sampled message gives KEM correctness.
module HQC.Agility where

open import Data.Bool.Base using (Bool; true)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import KEM.Base using (KEM)
import HQC.SaltedKEM as Salted

module _ {Seed PK SK Message Salt Key Coins Digest Cipher : Set}
  (expand : Seed → PK × SK × Message) (hash : PK → Digest)
  (derive : Digest → Message → Salt → Key × Coins)
  (reject : Digest → Message → Cipher × Salt → Key)
  (encrypt : PK → Message → Coins → Cipher) (decrypt : SK → Cipher → Message)
  (equal : Cipher → Cipher → Bool) (same : ∀ c → equal c c ≡ true) where

  open Salted.Transform expand hash derive reject encrypt decrypt equal same

  kem : KEM
  kem = record
    { Seed = Seed ; PublicKey = PK ; SecretKey = Seed ; Coins = Message × Salt ; Key = Key ; Ciphertext = Cipher × Salt
    ; keygen = λ s → proj₁ (expand s) , s
    ; encaps = λ pk (m , salt) → encaps pk m salt
    ; decaps = decaps }

  correct : ∀ seed m salt →
    decrypt (proj₁ (proj₂ (expand seed))) (proj₁ (proj₂ (encaps (proj₁ (expand seed)) m salt))) ≡ m →
    KEM.Correct kem seed (m , salt)
  correct = honest
