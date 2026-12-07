{-# OPTIONS --safe --without-K #-}
-- Unsafe RM blocks trigger one of the shell envelope's rival tests.
module HQC.UnsafeShellCoverage where

open import Data.Nat.Base using (ℕ; _*_; _≤_; _≤ᵇ_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; T)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (length)
open import Data.Vec.Base using (lookup; fromList)
open import Data.Product.Base using (Σ; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; subst)
import HQC.ReedMuller as RM
import HQC.ReedMullerVectors as V
open import HQC.ReedMullerFailure using (Competitor; competitors; symbol)
open import HQC.TieFairness using (0ˢ)
import HQC.UnsafeRival as U
import HQC.RivalEnumeration as E
import HQC.UnsafeOverlap as O
open import Probability.FixedWeight using (weight; common)

private
  truth : ∀ {b : Bool} → T b → b ≡ true
  truth {true} _ = refl

opaque
  get-rival : ∀ r (e : RM.Block 7 r) → U.Block.unsafe e ≡ true →
    Σ (RM.Symbol 7) (λ c → (c ≢ 0ˢ) Data.Product.Base.× (RM.distance e c ≤ RM.distance e 0ˢ))
  get-rival r e unsafe = U.Block.rival e unsafe

-- Keep the enumeration abstract during the dependent proof.
module General (K : ℕ) (choices : Fin K → Competitor)
  (complete : ∀ c → c ≢ 0ˢ → (c ≡ E.ones) ⊎ Σ (Fin K) (λ i → symbol (choices i) ≡ c)) where

  private
    hit : ∀ r (e : RM.Block 7 r) (c : Competitor) → RM.distance e (symbol c) ≤ RM.distance e 0ˢ →
      (32 * r ≤ᵇ common (V.codeword r (symbol c)) (lookup (V.flatten e))) ≡ true
    hit r e c near = truth {b = 32 * r ≤ᵇ common (V.codeword r (symbol c)) (lookup (V.flatten e))}
      (N.≤⇒≤ᵇ (O.balanced-close r e c near))

  all-one : ∀ r (e : RM.Block 7 r) c → c ≡ E.ones → RM.distance e c ≤ RM.distance e 0ˢ →
    64 * r ≤ weight (lookup (V.flatten e))
  all-one r e c eq near = O.ones-close r e (subst (λ x → RM.distance e x ≤ RM.distance e 0ˢ) eq near)

  from-rival : ∀ r (e : RM.Block 7 r) c → c ≢ 0ˢ → RM.distance e c ≤ RM.distance e 0ˢ →
    (64 * r ≤ weight (lookup (V.flatten e))) ⊎
    Σ (Fin K) (λ i → (32 * r ≤ᵇ common (V.codeword r (symbol (choices i))) (lookup (V.flatten e))) ≡ true)
  from-rival r e c nonzero near with complete c nonzero
  ... | inj₁ eq = inj₁ (all-one r e c eq near)
  ... | inj₂ (i , eq) = inj₂ (i , hit r e (choices i)
      (subst (λ x → RM.distance e x ≤ RM.distance e 0ˢ) (sym eq) near))

  coverage : ∀ r (e : RM.Block 7 r) → U.Block.unsafe e ≡ true →
    (64 * r ≤ weight (lookup (V.flatten e))) ⊎
    Σ (Fin K) (λ i → (32 * r ≤ᵇ common (V.codeword r (symbol (choices i))) (lookup (V.flatten e))) ≡ true)
  coverage r e unsafe with get-rival r e unsafe
  ... | c , nonzero , near = from-rival r e c nonzero near

module Listed = General (length competitors) (λ i → lookup (fromList competitors) i) E.complete
open Listed public using (coverage)
