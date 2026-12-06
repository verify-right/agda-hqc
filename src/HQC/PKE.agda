{-# OPTIONS --safe --without-K #-}
module HQC.PKE where

open import Coding.Binary
import Coding.CommutingShifts R as Shifts
import Fourier.CyclicGroup as Cyclic
import Algebra.FiniteSums R as S
open import Data.Bool.Properties using (xor-same)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≗_; cong; cong₂; trans)
import Algebra.Properties.CommutativeSemigroup Law.+-commutativeSemigroup as Add

-- Multiplication by a fixed word is an XOR-linear combination of rotations.
-- The coordinate map describes which coefficients reach the decoder.
module Core (predN : ℕ) {I : Set} (keep : I → Fin (suc predN)) where
  n = suc predN
  module Shift = Shifts.GroupAction (Cyclic.cyclic predN)

  infixl 7 _⋆_
  _⋆_ : Word n → Word n → Word n
  _⋆_ = Shift.F.act

  distribute : ∀ a b c → (a ⋆ (b ⊞ c)) ≐ ((a ⋆ b) ⊞ (a ⋆ c))
  distribute a b c i = trans
    (S.sum-cong n _ _ (λ t → Law.distribˡ (a t) (b (Shift.shift t i)) (c (Shift.shift t i))))
    (S.sum-add n (λ t → a t ∧ b (Shift.shift t i)) (λ t → a t ∧ c (Shift.shift t i)))

  distribute-left : ∀ a b c → ((a ⊞ b) ⋆ c) ≐ ((a ⋆ c) ⊞ (b ⋆ c))
  distribute-left a b c i = trans
    (S.sum-cong n _ _ (λ t → Law.distribʳ (c (Shift.shift t i)) (a t) (b t)))
    (S.sum-add n (λ t → a t ∧ c (Shift.shift t i)) (λ t → b t ∧ c (Shift.shift t i)))

  Codeword = I → Bool

  _⊕ᵢ_ : Codeword → Codeword → Codeword
  (a ⊕ᵢ b) i = a i xor b i

  project : Word n → Codeword
  project w i = w (keep i)

  publicPart : Word n → Word n → Word n → Word n
  publicPart h x y = x ⊞ (y ⋆ h)

  Ciphertext = Word n × Codeword

  encryptWord : Word n → Word n → Codeword → Word n → Word n → Word n → Ciphertext
  encryptWord h s c r₁ r₂ e =
    (r₁ ⊞ (r₂ ⋆ h)) , (c ⊕ᵢ project ((r₂ ⋆ s) ⊞ e))

  unmask : Word n → Ciphertext → Codeword
  unmask y (u , v) = v ⊕ᵢ project (y ⋆ u)

  noise : Word n → Word n → Word n → Word n → Word n → Codeword
  noise x y r₁ r₂ e = project (((r₂ ⋆ x) ⊞ (y ⋆ r₁)) ⊞ e)

  -- With the secret words fixed, the noise map is XOR-linear in the
  -- three ephemeral/error inputs.
  noise-add : ∀ x y r₁ r₂ e s₁ s₂ f i →
    (noise x y r₁ r₂ e i xor noise x y s₁ s₂ f i) ≡
    noise x y (r₁ ⊞ s₁) (r₂ ⊞ s₂) (e ⊞ f) i
  noise-add x y r₁ r₂ e s₁ s₂ f i = trans
    (trans (Add.medial (((r₂ ⋆ x) (keep i)) xor ((y ⋆ r₁) (keep i))) (e (keep i))
      (((s₂ ⋆ x) (keep i)) xor ((y ⋆ s₁) (keep i))) (f (keep i)))
      (cong (_xor (e (keep i) xor f (keep i)))
        (Add.medial ((r₂ ⋆ x) (keep i)) ((y ⋆ r₁) (keep i)) ((s₂ ⋆ x) (keep i)) ((y ⋆ s₁) (keep i)))))
    (cong (λ z → z xor (e (keep i) xor f (keep i)))
      (cong₂ _xor_ (E.sym (distribute-left r₂ s₂ x (keep i))) (E.sym (distribute y r₁ s₁ (keep i)))))

  private
    cancel : ∀ a b e t → (((a xor t) xor e) xor (b xor t)) ≡ ((a xor b) xor e)
    cancel a b e t rewrite Add.xy∙z≈xz∙y (a xor t) e (b xor t)
                         | Add.medial a t b t | xor-same t | Law.+-identityʳ (a xor b) = E.refl

  residual : ∀ h x y c r₁ r₂ e →
    unmask y (encryptWord h (publicPart h x y) c r₁ r₂ e) ≗ (c ⊕ᵢ noise x y r₁ r₂ e)
  residual h x y c r₁ r₂ e i = trans (Law.+-assoc (c i) (((r₂ ⋆ publicPart h x y) ⊞ e) (keep i))
    ((y ⋆ (r₁ ⊞ (r₂ ⋆ h))) (keep i))) (cong (c i xor_) simplify)
    where
    j = keep i
    simplify : ((((r₂ ⋆ publicPart h x y) ⊞ e) j) xor ((y ⋆ (r₁ ⊞ (r₂ ⋆ h))) j))
             ≡ (noise x y r₁ r₂ e i)
    simplify = trans (cong₂ _xor_
      (cong (_xor e j) (trans (distribute r₂ x (y ⋆ h) j)
        (cong (((r₂ ⋆ x) j) xor_) (Shift.commute r₂ y h j))))
      (distribute y r₁ (r₂ ⋆ h) j))
      (cancel ((r₂ ⋆ x) j) ((y ⋆ r₁) j) (e j) ((y ⋆ (r₂ ⋆ h)) j))

  -- Observation-respecting decoders may return a message or a failure value.
  module Codec {M A : Set} (encode : M → Codeword) (decode : Codeword → A)
               (respect : ∀ v w → v ≗ w → decode v ≡ decode w) where
    decrypt-correct : ∀ h x y m r₁ r₂ e expected →
      decode (encode m ⊕ᵢ noise x y r₁ r₂ e) ≡ expected →
      decode (unmask y (encryptWord h (publicPart h x y) (encode m) r₁ r₂ e)) ≡ expected
    decrypt-correct h x y m r₁ r₂ e expected correct =
      trans (respect _ _ (residual h x y (encode m) r₁ r₂ e)) correct
