{-# OPTIONS --safe --without-K #-}
-- Malformed ciphertexts in the executable KEM (`HQC.Implementation.Level`).
-- Re-encryption always gives a canonical byte string of uBytes + vBytes
-- bytes (`encrypt-length`, `encrypt-canonical`), and the comparison is
-- sound, so `SaltedKEM.Transform.outside-image` applies:
-- * `rejects-length`: a ciphertext body of any other length, and
-- * `rejects-noncanonical`: a body with a nonzero padding bit
-- decapsulate to the implicit-rejection key J(H(ek), σ, c, salt).
-- Correctly sized canonical bodies that are not encryptions are handled by
-- the same theorem (`Implementation.Level.rejects-outside`).
-- `decapsulate` first splits the received string at uBytes + vBytes, so a
-- string of the wrong total length changes the salt or the body.
open import Data.Nat.Base using (ℕ; NonZero)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool)
open import Data.Vec.Base using (Vec)
open import Data.Product.Base using (_×_)
open import HQC.Byte using (Byte)
open import HQC.Implementation using (Bytes)

module HQC.ImplementationRejection
  (n : ℕ) .{{_ : NonZero n}} (ω ωr ωe T : ℕ)
  (k n₁ copies : ℕ) (wire uBytes vBytes fuel : ℕ)
  (encode : Vec Byte k → Fin n₁ × Fin copies × Vec Bool 7 → Bool)
  (decode : (Fin n₁ × Fin copies × Vec Bool 7 → Bool) → Vec Byte k)
  (xof : Bytes → ℕ → Bytes) (sha3-256 sha3-512 : Bytes → Bytes) where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import HQC.Implementation using (Seq; []; _∷_; xorBits; indicator; indicator′; take; module Level)
open import HQC.SeqProperties using (length)
open import HQC.ImplementationEncoding using (length-take≤; module LayoutProperties)

open Level n ω ωr ωe T k n₁ copies wire uBytes vBytes fuel encode decode xof sha3-256 sha3-512
open LayoutProperties n wire uBytes vBytes

private
  xor-left : ∀ a b → length (xorBits a b) ≤ length a
  xor-left [] b = z≤n
  xor-left (x ∷ a) [] = z≤n
  xor-left (x ∷ a) (y ∷ b) = s≤s (xor-left a b)

  xor-right : ∀ a b → length (xorBits a b) ≤ length b
  xor-right [] b = z≤n
  xor-right (x ∷ a) [] = z≤n
  xor-right (x ∷ a) (y ∷ b) = s≤s (xor-right a b)

  length-indicator′ : ∀ m i s → length (indicator′ m i s) ≡ m
  length-indicator′ zero i s = refl
  length-indicator′ (suc m) i s = cong suc (length-indicator′ m (suc i) s)


encrypt-length : ∀ ek m θ → length (encrypt ek m θ) ≡ uBytes + vBytes
encrypt-length ek m θ = length-serialize (encryptWords ek m θ)

encrypt-canonical : n ≤ 8 * uBytes → wire ≤ 8 * vBytes → ∀ ek m θ → Canonical (encrypt ek m θ)
encrypt-canonical nu wv ek m θ = serialize-canonical (proj₁ w) (proj₂ w)
  (subst (length (proj₁ w) ≤_) (length-indicator′ n 0 _) (xor-left (indicator n _) _)) nu
  (NP.≤-trans (xor-right _ (take wire _)) (length-take≤ wire _)) wv
  where w = encryptWords ek m θ

rejects-length : ∀ seed c salt → length c ≢ uBytes + vBytes →
  decaps seed (c , salt) ≡ rejectKey (hashKey (proj₁ (expand seed))) (proj₂ (proj₂ (expand seed))) (c , salt)
rejects-length seed c salt wrong = rejects-outside seed c salt
  (λ m θ eq → wrong (trans (cong length eq) (encrypt-length (proj₁ (expand seed)) m θ)))

rejects-noncanonical : n ≤ 8 * uBytes → wire ≤ 8 * vBytes → ∀ seed c salt → ¬ Canonical c →
  decaps seed (c , salt) ≡ rejectKey (hashKey (proj₁ (expand seed))) (proj₂ (proj₂ (expand seed))) (c , salt)
rejects-noncanonical nu wv seed c salt bad = rejects-outside seed c salt
  (λ m θ eq → bad (subst Canonical (sym eq) (encrypt-canonical nu wv (proj₁ (expand seed)) m θ)))
