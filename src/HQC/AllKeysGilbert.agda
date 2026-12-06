{-# OPTIONS --safe --without-K #-}
-- A code correcting every HQC noise word without key-dependent decoding.
-- Related: Lemma 4 of https://eprint.iacr.org/2025/648.
open import Data.Nat.Base using (ℕ; suc; _≤_)
module HQC.AllKeysGilbert (predN w wr : ℕ) (w≤n : w ≤ suc predN) (wr≤n : wr ≤ suc predN) where

open import Data.Bool.Base using (Bool; true; false; T)
import Data.Bool.Properties as B
open import Data.Nat.Base using (_≡ᵇ_; _*_; _^_)
import Data.Nat.Properties as N
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup; tabulate)
import Data.Vec.Properties as VP
open import Data.Product.Base using (Σ; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Coding.Binary using (Word; zero; _≐_; _⊞_; _xor_)
open import Probability.Finite using (Finite)
open import Probability.FixedWeight using (weight; count; choose)
open import Probability.WordEnumeration using (fixed-vector; fixed-vector-weight)
open import Probability.TupleImages using (valid)
import Coding.ImageGilbert as IG
import Coding.ContextualCorrection as CC
import HQC.DifferenceCount predN w wr as Global
import HQC.KnownKeyGilbertBound predN w wr w≤n wr≤n as Known

n = suc predN
private
  true-of-T : ∀ {b} → T b → b ≡ true
  true-of-T {true} _ = refl
  true-of-T {false} ()
  secret = fixed-vector n w w≤n
  error = fixed-vector n wr wr≤n
  secret-ok : (weight (lookup secret) ≡ᵇ w) ≡ true
  secret-ok = true-of-T (N.≡⇒≡ᵇ _ _ (fixed-vector-weight n w w≤n))
  error-ok : (weight (lookup error) ≡ᵇ wr) ≡ true
  error-ok = true-of-T (N.≡⇒≡ᵇ _ _ (fixed-vector-weight n wr wr≤n))
  repeated : Global.Tuple
  repeated = secret ∷ secret ∷ error ∷ error ∷ error ∷ secret ∷ secret ∷ error ∷ error ∷ error ∷ []
  repeated-valid : valid Global.component repeated ≡ true
  repeated-valid rewrite secret-ok | error-ok = refl
  repeated-zero : Global.difference repeated ≡ tabulate zero
  repeated-zero = VP.tabulate-cong (λ i → B.xor-same (Global.Core.noise (lookup secret) (lookup secret)
    (lookup error) (lookup error) (lookup error) i))
  zero-in : Global.image (tabulate zero) ≡ true
  zero-in = subst (λ v → Global.image v ≡ true) repeated-zero (Global.complete repeated repeated-valid)

module Adapter = IG Global.image zero-in
open Adapter using (module Construction; constructed; code-size; difference-count) public
Code = Construction.Code.carrier constructed

size-bound : 2 ^ n ≤ code-size * (choose n w ^ 4 * choose n wr ^ 6)
size-bound = N.≤-trans Construction.size-bound
  (N.*-monoʳ-≤ code-size (N.≤-trans (N.≤-reflexive difference-count) Global.lemma-4-count))

-- The context is forgotten: errors may come from different valid keys.
AnyError : Word n → Set
AnyError u = Σ Known.Construction.Context (λ key → Known.Error key u)
module Correct = CC {Context = ⊤} (λ _ → AnyError) Code

private
  all-safe : ∀ u → Code u → Correct.Difference tt u → u ≐ zero
  all-safe u cu (a , ((x ∷ y ∷ []) , ea) , b , ((x′ ∷ y′ ∷ []) , eb) , sum) =
    Construction.Code.avoids constructed u cu (subst (λ z → Global.image z ≡ true) (sym image-eq) (Global.complete tuple tuple-valid))
    where
    open Known.Construction.Error
    tuple : Global.Tuple
    tuple = x ∷ y ∷ r₁ ea ∷ r₂ ea ∷ e ea ∷ x′ ∷ y′ ∷ r₁ eb ∷ r₂ eb ∷ e eb ∷ []
    tuple-valid : valid Global.component tuple ≡ true
    tuple-valid rewrite x-valid ea | y-valid ea | r₁-valid ea | r₂-valid ea | e-valid ea |
      x-valid eb | y-valid eb | r₁-valid eb | r₂-valid eb | e-valid eb = refl
    image-eq : tabulate u ≡ Global.difference tuple
    image-eq = VP.tabulate-cong (λ i → trans (sum i) (cong₂ _xor_ (output ea i) (output eb i)))

-- A single codeword is identified even when the two candidate errors use
-- different secret keys; no key-dependent decoder is assumed.
unique-correction : ∀ c d a b → Code c → Code d → AnyError a → AnyError b →
  (c ⊞ a) ≐ (d ⊞ b) → c ≐ d
unique-correction = CC.sufficient (λ _ → AnyError) Code
  (Coding.SubspaceExtension.Subspace.closed (Construction.Code.space constructed))
  (λ _ → all-safe) tt
  where import Coding.SubspaceExtension
