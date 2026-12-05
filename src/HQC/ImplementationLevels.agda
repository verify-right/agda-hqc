{-# OPTIONS --safe --without-K #-}
-- `HQC.Implementation` at HQC-1, HQC-3 and HQC-5 (reference v5.1.0
-- parameters.h), with the concatenated codes of `HQC.Parameters`. The fuel
-- is the certified bound of `KeygenSampler`: 2ω·f candidates with f = 18,
-- 26, 31.
module HQC.ImplementationLevels where

open import HQC.Byte using (Byte)
open import Data.Nat.Base using (ℕ; NonZero; nonZero)
import HQC.Parameters as P
open import HQC.Implementation using (module Level; Bytes)

module HQC1 (xof : Bytes → ℕ → Bytes) (sha3-256 sha3-512 : Bytes → Bytes) =
  Level 17669 67 76 76 16767881 16 46 3 17664 2209 2208 2412
    P.HQC1.Code.encode P.HQC1.Code.decode xof sha3-256 sha3-512

module HQC3 (xof : Bytes → ℕ → Bytes) (sha3-256 sha3-512 : Bytes → Bytes) =
  Level 35851 101 114 114 16742417 24 56 5 35840 4482 4480 5252
    P.HQC3.Code.encode P.HQC3.Code.decode xof sha3-256 sha3-512

module HQC5 (xof : Bytes → ℕ → Bytes) (sha3-256 sha3-512 : Bytes → Bytes) =
  Level 57637 132 150 150 16772367 32 90 5 57600 7205 7200 8184
    P.HQC5.Code.encode P.HQC5.Code.decode xof sha3-256 sha3-512
