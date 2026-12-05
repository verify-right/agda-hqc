{-# OPTIONS --safe --without-K #-}
-- Events of HQC decryption as events of the encryption samples.
--
-- For fixed keys and message, any decision F made from the decrypted
-- codeword is a function of (r₁, r₂, e). If F gives equal answers on
-- pointwise equal codewords (as `Concatenated.decode-cong` and
-- `block-cong` show for the HQC decoder and its blocks), then this event
-- gives equal answers on pointwise equal samples (`event-respects`),
-- because the noise is congruent in (r₁, r₂, e) (`noise-cong`) and
-- decryption returns c ⊕ noise (`PKE.Core.residual`). So
-- `EncryptionSampler.encryption-transfer` applies (`decryption-transfer`):
--   Pr_sampler[F fails] ≤ (a/10⁵)³ · Pr_uniform[F fails].
-- The words have length n = w + r with w = suc w′.
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Fin.Base using (Fin)
module HQC.EncryptionEvents (w′ r : ℕ) {I : Set} (keep : I → Fin (suc (w′ + r))) where

open import Data.Nat.Base using (_*_; _≤_; _^_)
open import Data.Bool.Base using (Bool; true; false; _∧_; _xor_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≗_; refl; sym; trans; cong; cong₂)
open import Coding.Binary using (R; Word; _∧_)
import Algebra.FiniteSums R as S
open import Probability.FixedWeight using (count; choose)
open import Probability.Counting using (indicator)
open import Probability.Floyd using (agree-sound)
open import Probability.SamplerTransfer using (module FloydTriple; Σ; Respects; elements)
open import HQC.Sampler using (word; Upper)
open import HQC.EncryptionSampler using (Transferred; encryption-transfer; Triple)
open import HQC.PKE using (module Core)
open Core (w′ + r) keep using (_⋆_; Codeword; _⊕ᵢ_; noise; unmask; encryptWord; publicPart; residual; module Shift)

private
  n = suc (w′ + r)

  ⋆-congˡ : ∀ {a a′ : Word n} f → a ≗ a′ → (a ⋆ f) ≗ (a′ ⋆ f)
  ⋆-congˡ f eq i = S.sum-cong n _ _ (λ t → cong (_∧ f (Shift.shift t i)) (eq t))

  ⋆-congʳ : ∀ a {f f′ : Word n} → f ≗ f′ → (a ⋆ f) ≗ (a ⋆ f′)
  ⋆-congʳ a eq i = S.sum-cong n _ _ (λ t → cong (a t ∧_) (eq (Shift.shift t i)))

  ∧-split : ∀ {a b} → a ∧ b ≡ true → a ≡ true × b ≡ true
  ∧-split {true} {true} _ = refl , refl

noise-cong : ∀ x y {r₁ r₁′ r₂ r₂′ e e′ : Word n} → r₁ ≗ r₁′ → r₂ ≗ r₂′ → e ≗ e′ →
  noise x y r₁ r₂ e ≗ noise x y r₁′ r₂′ e′
noise-cong x y {r₂ = r₂} p₁ p₂ pₑ i =
  cong₂ _xor_ (cong₂ _xor_ (⋆-congˡ x p₂ (keep i)) (⋆-congʳ y p₁ (keep i))) (pₑ (keep i))

-- The noise is also congruent in the keys.
noise-cong-keys : ∀ {x x′ y y′ : Word n} r₁ r₂ e → x ≗ x′ → y ≗ y′ →
  noise x y r₁ r₂ e ≗ noise x′ y′ r₁ r₂ e
noise-cong-keys r₁ r₂ e px py i =
  cong₂ _xor_ (cong₂ _xor_ (⋆-congʳ r₂ px (keep i)) (⋆-congˡ r₁ py (keep i))) refl

module _ (F : Codeword → Bool) (F-cong : ∀ u v → u ≗ v → F u ≡ F v) (h x y : Word n) (c : Codeword) where

  -- F applied to the decryption of the ciphertext made from ((r₁, r₂), e).
  event : Triple (suc w′) r → Bool
  event ((r₁ , r₂) , e) = F (unmask y (encryptWord h (publicPart h x y) c r₁ r₂ e))

  -- The same event, read off the noise.
  event-noise : ∀ p → event p ≡ F (c ⊕ᵢ noise x y (proj₁ (proj₁ p)) (proj₂ (proj₁ p)) (proj₂ p))
  event-noise ((r₁ , r₂) , e) = F-cong _ _ (residual h x y c r₁ r₂ e)

  event-respects : Respects (FloydTriple.E3 word (suc w′) r) (λ p → indicator (event p))
  event-respects {(r₁ , r₂) , e} {(r₁′ , r₂′) , e′} eq =
    let ab , ec = ∧-split eq
        a , b = ∧-split ab
    in cong indicator (trans (event-noise ((r₁ , r₂) , e))
         (trans (F-cong _ _ (λ i → cong (c i xor_) (noise-cong x y (agree-sound r₁ r₁′ a) (agree-sound r₂ r₂′ b) (agree-sound e e′ ec) i)))
                (sym (event-noise ((r₁′ , r₂′) , e′)))))

  -- (10⁵·C(n, w))³ · #{seed triples with F} ≤ (a·N^w)³ · #{weight-w triples with F}.
  decryption-transfer : ∀ a → Upper (suc w′) r a → Transferred (suc w′) r a event
  decryption-transfer a up = encryption-transfer (suc w′) r a up event (λ {p} {q} → event-respects {p} {q})
