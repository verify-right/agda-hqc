{-# OPTIONS --safe --without-K #-}
-- End-to-end correspondence for the executable HQC PKE of one parameter set
-- (`HQC.Implementation.Level`).
--
-- Hypotheses on the external primitives (`Interface`): SHAKE256 returns
-- the requested number of bytes and SHA3-512 returns 64 bytes. Parameter
-- facts: the code occupies ℓ = n₁·copies·128 ≤ n bits, n ≤ 8·uBytes,
-- ℓ ≤ 8·vBytes, ω_r, ω_e ≤ n; the decoder respects pointwise equality.
--
-- `keygen-correct`: if `keygenPKE seed` returns (ek, y), then x with
-- `keypair … = just (y , x)` exists, and for every message m and every θ
--   decrypt y (encrypt ek m θ) ≡ decode (encode m ⊕ noise X Y R₁ R₂ E),
-- where X, Y, R₁, R₂, E are the membership words of the supports the
-- executable samplers produce. By `ImplementationSamplers` these supports
-- are those of the specification samplers (`keypair-spec`,
-- `support2-spec`). Executable decryption is therefore correct exactly when
-- the specification decoder corrects the noise; the conditional
-- probability bounds of `HQC.KeyFailure` apply to it.
-- Nothing here concerns the distribution of the hash outputs.
open import Data.Nat.Base using (ℕ; suc; _*_; _≤_)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool)
open import Data.Vec.Base using (Vec)
open import Data.Product.Base using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≗_)
open import HQC.Byte using (Byte)
open import HQC.Implementation using (Bytes)
open import HQC.SeqProperties using (length)

module HQC.ImplementationEndToEnd (predN : ℕ) (ω ωr ωe T : ℕ)
  (k n₁ copies : ℕ) (wire uBytes vBytes fuel : ℕ)
  (encode : Vec Byte k → Fin n₁ × Fin copies × Vec Bool 7 → Bool)
  (decode : (Fin n₁ × Fin copies × Vec Bool 7 → Bool) → Vec Byte k)
  (xof : Bytes → ℕ → Bytes) (sha3-256 sha3-512 : Bytes → Bytes)
  -- Interface laws of the primitives.
  (xof-length : ∀ s m → length (xof s m) ≡ m)
  (sha3-512-length : ∀ s → length (sha3-512 s) ≡ 64)
  -- Code and parameters.
  (decode-cong : ∀ a b → a ≗ b → decode a ≡ decode b)
  (blocks : n₁ * (copies * 128) ≡ wire) (wire≤n : wire ≤ suc predN)
  (nu : suc predN ≤ 8 * uBytes) (wv : wire ≤ 8 * vBytes)
  (ωr≤n : ωr ≤ suc predN) (ωe≤n : ωe ≤ suc predN) where

open import Data.Nat.Base using (zero; _+_; _∸_; _<_; _^_; z≤n)
import Data.Nat.Properties as NP
open import Data.List.Base as L using (List; []; _∷_)
import Data.List.Properties as LP
open import Data.List.Relation.Unary.All using (All; [])
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import HQC.Byte using (byte)
open import HQC.Implementation using (Seq; []; _∷_; _++_; take; drop; bits; numbers; support2; keypair; module Level; module Layouts)
open import HQC.SeqProperties using (length-take; length-drop)
open import HQC.ImplementationEncoding using (length-bits; numbers-below; length-numbers; module LayoutProperties)
open import HQC.ImplementationSupports using (OnJust; module KeygenSupports; module EncryptionSupports)
import HQC.ImplementationPKE as PKEBridge

private
  n = suc predN

open Level n ω ωr ωe T k n₁ copies wire uBytes vBytes fuel encode decode xof sha3-256 sha3-512
open PKEBridge predN k n₁ copies wire uBytes vBytes encode decode decode-cong blocks wire≤n nu wv hiding (n)
open Layouts n wire uBytes vBytes using (publicKey; parsePublic)
open LayoutProperties n wire uBytes vBytes using (parsePublic-publicKey)
open KeygenSupports n T using (keypair-supports)
open EncryptionSupports n using (support2-supports)

length-random : ∀ seed → length (random seed) ≡ n
length-random seed = length-take n (bits (xof seed uBytes))
  (subst (n ≤_) (sym (trans (length-bits (xof seed uBytes)) (cong (8 *_) (xof-length seed uBytes)))) nu)

------------------------------------------------------------------------
-- Encryption coins: the supports `encryptWords` derives from θ.

words : Bytes → List ℕ
words θ = numbers 4 (ωr + ωe + ωr) (xof θ (4 * (ωr + ωe + ωr)))

r₂ e r₁ : Bytes → List ℕ
r₂ θ = support2 n (L.take ωr (words θ))
e θ = support2 n (L.take ωe (L.drop ωr (words θ)))
r₁ θ = support2 n (L.drop (ωr + ωe) (words θ))

private
  below : ∀ θ → All (_< 2 ^ 32) (words θ)
  below θ = numbers-below 4 (ωr + ωe + ωr) _

  length-words : ∀ θ → L.length (words θ) ≡ ωr + ωe + ωr
  length-words θ = length-numbers 4 (ωr + ωe + ωr) _

  take≤ : ∀ m (xs : List ℕ) → L.length (L.take m xs) ≤ m
  take≤ m xs = subst (_≤ m) (sym (LP.length-take m xs)) (NP.m⊓n≤m m _)

good₂ : ∀ θ → Good (r₂ θ)
good₂ θ = support2-supports (L.take ωr (words θ)) (AllP.take⁺ ωr (below θ)) (NP.≤-trans (take≤ ωr _) ωr≤n)

goodₑ : ∀ θ → Good (e θ)
goodₑ θ = support2-supports (L.take ωe (L.drop ωr (words θ))) (AllP.take⁺ ωe (AllP.drop⁺ ωr (below θ)))
  (NP.≤-trans (take≤ ωe _) ωe≤n)

good₁ : ∀ θ → Good (r₁ θ)
good₁ θ = support2-supports (L.drop (ωr + ωe) (words θ)) (AllP.drop⁺ (ωr + ωe) (below θ))
  (subst (_≤ n) (sym (trans (LP.length-drop (ωr + ωe) (words θ)) (trans (cong (_∸ (ωr + ωe)) (length-words θ)) (NP.m+n∸m≡n (ωr + ωe) ωr)))) ωr≤n)

------------------------------------------------------------------------
-- Encryption then decryption.

encrypt-correct : ∀ seed s₀ x y → length seed ≡ 32 → length s₀ ≡ n → Good y →
  (∀ j → A s₀ j ≡ P.publicPart (A (random seed)) (M x) (M y) j) → ∀ m θ →
  decrypt y (encrypt (publicKey seed s₀) m θ) ≡ decode (encode m P.⊕ᵢ P.noise (M x) (M y) (M (r₁ θ)) (M (r₂ θ)) (M (e θ)))
encrypt-correct seed s₀ x y lseed ls gy pk m θ =
  Words′.decrypt-noise h′ s′ (length-random _) ls′ (r₁ θ) (r₂ θ) (e θ) (good₁ θ) (good₂ θ) (goodₑ θ) (encode m) x y gy pk′
  where
  pp = parsePublic-publicKey seed s₀ lseed ls nu
  h′ = random (proj₁ (parsePublic (publicKey seed s₀)))
  s′ = proj₂ (parsePublic (publicKey seed s₀))
  ls′ : length s′ ≡ n
  ls′ = trans (cong (λ w → length (proj₂ w)) pp) ls
  pk′ : ∀ j → A s′ j ≡ P.publicPart (A h′) (M x) (M y) j
  pk′ = subst (λ w → ∀ j → A (proj₂ w) j ≡ P.publicPart (A (random (proj₁ w))) (M x) (M y) j) (sym pp) pk

------------------------------------------------------------------------
-- Key generation, encryption, decryption.

keygen-correct : ∀ seed → OnJust (λ (ek , y) →
    Σ (List ℕ) λ x → keypair n T ω (numbers 3 fuel (xof (take 32 (sha3-512 (seed ++ byte 2 ∷ []))) (3 * fuel))) ≡ just (y , x)
      × ∀ m θ → decrypt y (encrypt ek m θ) ≡ decode (encode m P.⊕ᵢ P.noise (M x) (M y) (M (r₁ θ)) (M (r₂ θ)) (M (e θ))))
  (keygenPKE seed)
keygen-correct seed with sha3-512 (seed ++ byte 2 ∷ []) in ep
... | pair with keypair n T ω (numbers 3 fuel (xof (take 32 pair) (3 * fuel))) | keypair-supports ω (numbers 3 fuel (xof (take 32 pair) (3 * fuel)))
...   | nothing | _ = tt
...   | just (y , x) | (gy , gx) = x , refl , λ m θ → encrypt-correct seed′ s₀ x y lseed (Pub.length-u) gy Pub.u-spec m θ
  where
  seed′ = drop 32 pair
  lseed : length seed′ ≡ 32
  lseed = trans (length-drop 32 pair) (cong (_∸ 32) (trans (cong length (sym ep)) (sha3-512-length _)))
  -- x + y·h has the shape of u = r₁ + r₂·h.
  module Pub = Words′ (random seed′) (random seed′) (length-random seed′) (length-random seed′) x y [] gx gy (_ , []) (λ _ → Data.Bool.Base.false)
  s₀ = Pub.u
