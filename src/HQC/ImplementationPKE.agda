{-# OPTIONS --safe --without-K #-}
-- The executable PKE (`HQC.Implementation.Level`) computes the
-- specification PKE (`PKE.Core`) on the words its samplers produce.
--
-- Spec words: a support s (distinct positions below n) is the word
-- M s j = [j ∈ s]; a dense word v of n bits is A v j = v(j). Coordinates of
-- the code sit at `keep x = position x` (`ImplementationWire.Layout`), which
-- needs n₁·copies·128 = ℓ ≤ n.
--
-- * `product-spec`: at (multiply n ts v) j = (M ts ⋆ A v)(j).
-- * `received-spec`: for u = r₁ + r₂·h and v = c + truncate(r₂·s + e), the
--   word the executable decoder reads, fromWire (v + truncate(y·u)), is
--   pointwise `unmask (M y) (encryptWord (A h) (A s) c (M r₁) (M r₂) (M e))`.
-- * `decrypt-spec`: `decrypt y (serialize (u , v))` is the spec decoder
--   applied to that word; for a public key s = x + y·h it is
--   decode (encode m ⊕ noise) (`PKE.Core.residual`), so the executable
--   decrypts correctly exactly when the specification does.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool)
open import Data.Vec.Base using (Vec)
open import Data.Product.Base using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≗_)
open import HQC.Byte using (Byte)
open import HQC.Implementation using (Bytes)

module HQC.ImplementationPKE (predN : ℕ)
  (k n₁ copies wire uBytes vBytes : ℕ)
  (encode : Vec Byte k → Fin n₁ × Fin copies × Vec Bool 7 → Bool)
  (decode : (Fin n₁ × Fin copies × Vec Bool 7 → Bool) → Vec Byte k)
  (decode-cong : ∀ a b → a ≗ b → decode a ≡ decode b)
  (blocks : n₁ Data.Nat.Base.* (copies Data.Nat.Base.* 128) ≡ wire)
  (wire≤n : wire Data.Nat.Base.≤ suc predN)
  (nu : suc predN Data.Nat.Base.≤ 8 Data.Nat.Base.* uBytes)
  (wv : wire Data.Nat.Base.≤ 8 Data.Nat.Base.* vBytes) where

open import Data.Nat.Base using (zero; _+_; _*_; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (true; false; _∧_; _xor_)
open import Data.Fin.Base using (toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ<n; toℕ-fromℕ<)
open import Data.List.Base as L using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Coding.Binary using (Word; _⊞_)
import Algebra.FiniteSums Coding.Binary.R as Sum
open import Probability.FloydSupport using (member)
open import HQC.Implementation using (Seq; Bits; []; _∷_; take; xorBits; indicator; indicator′; multiply; module Wire; module Layouts; module Decryption)
open import HQC.SeqProperties using (at; length; at-take; length-take; length-xor)
open import HQC.ImplementationCorrect predN using (multiply-spec; length-multiply)
open import HQC.ImplementationWire using (module Layout)
open import HQC.ImplementationEncoding using (module LayoutProperties)
open import HQC.ImplementationSupports using (Distinct; module Words)
import HQC.Sparse predN as S
import HQC.PKE as PKE

n = suc predN
open Wire n₁ copies using (toWire; fromWire)
open Layout n₁ copies using (position; toWire-spec; fromWire-spec; length-toWire)
open Words predN using (toFins; toℕ-toFins; expand-member)
open Layouts n wire uBytes vBytes using (serialize)
open LayoutProperties n wire uBytes vBytes using (parse-serialize)
open Decryption n n₁ copies wire uBytes vBytes decode using (decrypt)

-- Positions of the code inside the ring.
keep : Fin n₁ × Fin copies × Vec Bool 7 → Fin n
keep x = fromℕ< (NP.<-≤-trans (subst (toℕ (position x) <_) blocks (toℕ<n (position x))) wire≤n)

keep-toℕ : ∀ x → toℕ (keep x) ≡ toℕ (position x)
keep-toℕ x = toℕ-fromℕ< _

keep-below : ∀ x → toℕ (position x) < wire
keep-below x = subst (toℕ (position x) <_) blocks (toℕ<n (position x))

module P = PKE.Core predN keep
open P using (_⋆_; unmask; encryptWord; publicPart; noise; residual; _⊕ᵢ_)

-- Spec words of supports and dense words.
M : List ℕ → Word n
M s j = member (toℕ j) s

A : Bits → Word n
A v j = at v (toℕ j)

Good : List ℕ → Set
Good s = Distinct s × All (Data.Nat.Base._< n) s

------------------------------------------------------------------------
-- Coordinates.

private
  at-xor′ : ∀ a b i → i < length a → i < length b → at (xorBits a b) i ≡ at a i xor at b i
  at-xor′ (x ∷ a) (y ∷ b) zero _ _ = refl
  at-xor′ (x ∷ a) (y ∷ b) (suc i) (s≤s la) (s≤s lb) = at-xor′ a b i la lb

  at-indicator′ : ∀ m i s j → j < m → at (indicator′ m i s) j ≡ member (i + j) s
  at-indicator′ (suc m) i s zero _ = cong (λ p → member p s) (sym (NP.+-identityʳ i))
  at-indicator′ (suc m) i s (suc j) (s≤s lt) = trans (at-indicator′ m (suc i) s j lt) (cong (λ p → member p s) (sym (NP.+-suc i j)))

  length-indicator′ : ∀ m i s → length (indicator′ m i s) ≡ m
  length-indicator′ zero i s = refl
  length-indicator′ (suc m) i s = cong suc (length-indicator′ m (suc i) s)

  act-cong : ∀ (a a′ b b′ : Word n) → (∀ t → a t ≡ a′ t) → (∀ t → b t ≡ b′ t) → ∀ i → (a ⋆ b) i ≡ (a′ ⋆ b′) i
  act-cong a a′ b b′ ea eb i = Sum.sum-cong n (λ t → a t ∧ b (P.Shift.shift t i)) (λ t → a′ t ∧ b′ (P.Shift.shift t i))
    (λ t → cong₂ _∧_ (ea t) (eb (P.Shift.shift t i)))

at-indicator : ∀ s j → at (indicator n s) (toℕ j) ≡ M s j
at-indicator s j = at-indicator′ n 0 s (toℕ j) (toℕ<n j)

product-spec : ∀ ts → Good ts → ∀ v → length v ≡ n → ∀ j → at (multiply n ts v) (toℕ j) ≡ (M ts ⋆ A v) j
product-spec ts (d , b) v len j =
  trans (multiply-spec ts v len (toℕ j) (toℕ<n j))
  (trans (cong (λ l → S.multiplyAt l (at v) (toℕ j)) (sym (toℕ-toFins ts b)))
  (trans (S.indexed-product (toFins ts b) (at v) j)
  (trans (S.sparse-product (toFins ts b) (A v) j)
         (act-cong (S.expand (toFins ts b)) (M ts) (A v) (A v) (expand-member ts b d) (λ _ → refl) j))))

------------------------------------------------------------------------
-- Encryption and the decoder input.

module Words′ (h s : Bits) (lh : length h ≡ n) (ls : length s ≡ n)
              (r₁ r₂ e : List ℕ) (g₁ : Good r₁) (g₂ : Good r₂) (gₑ : Good e)
              (c : Fin n₁ × Fin copies × Vec Bool 7 → Bool) where

  u : Bits
  u = xorBits (indicator n r₁) (multiply n r₂ h)

  v : Bits
  v = xorBits (toWire c) (take wire (xorBits (multiply n r₂ s) (indicator n e)))

  length-u : length u ≡ n
  length-u = trans (length-xor (indicator n r₁) (multiply n r₂ h) (trans (length-indicator′ n 0 r₁) (sym (length-multiply r₂ h lh))))
                   (length-indicator′ n 0 r₁)

  private
    inner = xorBits (multiply n r₂ s) (indicator n e)
    length-inner : length inner ≡ n
    length-inner = trans (length-xor (multiply n r₂ s) (indicator n e) (trans (length-multiply r₂ s ls) (sym (length-indicator′ n 0 e))))
                         (length-multiply r₂ s ls)
    length-cut : length (take wire inner) ≡ wire
    length-cut = length-take wire inner (subst (wire ≤_) (sym length-inner) wire≤n)

  length-v : length v ≡ wire
  length-v = trans (length-xor (toWire c) (take wire inner) (trans (trans (length-toWire c) blocks) (sym length-cut)))
                   (trans (length-toWire c) blocks)

  -- u is the spec word r₁ + r₂·h.
  u-spec : ∀ j → A u j ≡ (M r₁ ⊞ (M r₂ ⋆ A h)) j
  u-spec j = trans (at-xor′ (indicator n r₁) (multiply n r₂ h) (toℕ j)
                      (subst (toℕ j <_) (sym (length-indicator′ n 0 r₁)) (toℕ<n j))
                      (subst (toℕ j <_) (sym (length-multiply r₂ h lh)) (toℕ<n j)))
                   (cong₂ _xor_ (at-indicator r₁ j) (product-spec r₂ g₂ h lh j))

  -- The decoder reads unmask y (encryptWord h s c r₁ r₂ e).
  received-spec : ∀ y → Good y → ∀ x →
    fromWire (xorBits v (take wire (multiply n y u))) x
      ≡ unmask (M y) (encryptWord (A h) (A s) c (M r₁) (M r₂) (M e)) x
  received-spec y gy x =
    trans (fromWire-spec _ x)
    (trans (at-xor′ v (take wire (multiply n y u)) p (subst (p <_) (sym length-v) p<)
              (subst (p <_) (sym (length-take wire _ (subst (wire ≤_) (sym (length-multiply y u length-u)) wire≤n))) p<))
    (cong₂ _xor_ v-at
       (trans (at-take wire (multiply n y u) p p<)
       (trans (cong (at (multiply n y u)) (sym (keep-toℕ x)))
       (trans (product-spec y gy u length-u (keep x))
              (act-cong (M y) (M y) (A u) (M r₁ ⊞ (M r₂ ⋆ A h)) (λ _ → refl) u-spec (keep x)))))))
    where
    p = toℕ (position x)
    p< = keep-below x
    v-at : at v p ≡ (c ⊕ᵢ P.project ((M r₂ ⋆ A s) ⊞ M e)) x
    v-at = trans (at-xor′ (toWire c) (take wire inner) p
                    (subst (p <_) (sym (trans (length-toWire c) blocks)) p<) (subst (p <_) (sym length-cut) p<))
           (cong₂ _xor_ (toWire-spec c x)
             (trans (at-take wire inner p p<)
             (trans (cong (at inner) (sym (keep-toℕ x)))
             (trans (at-xor′ (multiply n r₂ s) (indicator n e) (toℕ (keep x))
                       (subst (toℕ (keep x) <_) (sym (length-multiply r₂ s ls)) (toℕ<n (keep x)))
                       (subst (toℕ (keep x) <_) (sym (length-indicator′ n 0 e)) (toℕ<n (keep x))))
                    (cong₂ _xor_ (product-spec r₂ g₂ s ls (keep x)) (at-indicator e (keep x)))))))

  -- Executable decryption of the serialized ciphertext is the spec decoder.
  decrypt-spec : ∀ y → Good y →
    decrypt y (serialize (u , v)) ≡ decode (unmask (M y) (encryptWord (A h) (A s) c (M r₁) (M r₂) (M e)))
  decrypt-spec y gy = trans
    (cong (λ w → decode (fromWire (xorBits (proj₂ w) (take wire (multiply n y (proj₁ w))))))
          (parse-serialize u v length-u nu length-v wv))
    (decode-cong _ _ (received-spec y gy))

  -- With a public key s = x + y·h: the decoder sees c ⊕ noise
  -- (`PKE.Core.residual`), so executable and spec decryption agree.
  decrypt-noise : ∀ x y → Good y → (∀ j → A s j ≡ publicPart (A h) (M x) (M y) j) →
    decrypt y (serialize (u , v)) ≡ decode (c ⊕ᵢ noise (M x) (M y) (M r₁) (M r₂) (M e))
  decrypt-noise x y gy pk = trans (decrypt-spec y gy) (decode-cong _ _ (λ i →
    trans (cong (λ b → b xor (M y ⋆ (M r₁ ⊞ (M r₂ ⋆ A h))) (keep i))
                (cong (c i xor_) (cong (_xor M e (keep i)) (act-cong (M r₂) (M r₂) (A s) (publicPart (A h) (M x) (M y)) (λ _ → refl) pk (keep i)))))
          (residual (A h) (M x) (M y) c (M r₁) (M r₂) (M e) i)))
