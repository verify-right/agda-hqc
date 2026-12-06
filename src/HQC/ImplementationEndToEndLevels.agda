{-# OPTIONS --safe --without-K #-}
-- `ImplementationEndToEnd` at HQC-1, HQC-3 and HQC-5 with the parameters of
-- `ImplementationLevels`. The parameter facts are checked by evaluation;
-- the remaining hypotheses are the interface laws of SHAKE256 and SHA3-512.
module HQC.ImplementationEndToEndLevels where

open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Nat.Properties using (_≤?_)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import HQC.Parameters as P
open import HQC.Implementation using (Bytes)
open import HQC.SeqProperties using (length)
import HQC.ImplementationEndToEnd as E

private
  le : ∀ a b {t : _} → a ≤ b
  le a b {t} = toWitness {a? = a ≤? b} t

module HQC1 (xof : Bytes → ℕ → Bytes) (sha3-256 sha3-512 : Bytes → Bytes)
            (xof-length : ∀ s m → length (xof s m) ≡ m) (sha3-512-length : ∀ s → length (sha3-512 s) ≡ 64) =
  E 17668 67 76 76 16767881 16 46 3 17664 2209 2208 2412
    P.HQC1.Code.encode P.HQC1.Code.decode xof sha3-256 sha3-512 xof-length sha3-512-length
    P.HQC1.Code.decode-cong refl (le 17664 17669) (le 17669 17672) (le 17664 17664) (le 76 17669) (le 76 17669)

module HQC3 (xof : Bytes → ℕ → Bytes) (sha3-256 sha3-512 : Bytes → Bytes)
            (xof-length : ∀ s m → length (xof s m) ≡ m) (sha3-512-length : ∀ s → length (sha3-512 s) ≡ 64) =
  E 35850 101 114 114 16742417 24 56 5 35840 4482 4480 5252
    P.HQC3.Code.encode P.HQC3.Code.decode xof sha3-256 sha3-512 xof-length sha3-512-length
    P.HQC3.Code.decode-cong refl (le 35840 35851) (le 35851 35856) (le 35840 35840) (le 114 35851) (le 114 35851)

module HQC5 (xof : Bytes → ℕ → Bytes) (sha3-256 sha3-512 : Bytes → Bytes)
            (xof-length : ∀ s m → length (xof s m) ≡ m) (sha3-512-length : ∀ s → length (sha3-512 s) ≡ 64) =
  E 57636 132 150 150 16772367 32 90 5 57600 7205 7200 8184
    P.HQC5.Code.encode P.HQC5.Code.decode xof sha3-256 sha3-512 xof-length sha3-512-length
    P.HQC5.Code.decode-cong refl (le 57600 57637) (le 57637 57640) (le 57600 57600) (le 150 57637) (le 150 57637)
