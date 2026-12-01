{-# OPTIONS --safe --cubical-compatible #-}
module HQC.Failure where

open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Fin.Base as F using (Fin)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; z≤n)
import Data.Nat.Properties as N
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans)
open import Data.Empty using (⊥-elim)

-- Common-denominator finite distributions, with arbitrary dependence among
-- the sampled inputs. A positive total mass permits division on both sides.
count : Bool → ℕ → ℕ
count false w = 0
count true  w = w

mass : ∀ {n} → (Fin n → ℕ) → (Fin n → Bool) → ℕ
mass {zero} w event = 0
mass {suc n} w event = count (event F.zero) (w F.zero) + mass (λ i → w (F.suc i)) (λ i → event (F.suc i))

private
  term : ∀ f b w → (b ≡ false → f ≡ false) → count f w ≤ count b w
  term false b w h = z≤n
  term true true w h = N.≤-refl
  term true false w h with h refl
  ... | ()

mass-mono : ∀ {n} w (f b : Fin n → Bool) →
  (∀ i → b i ≡ false → f i ≡ false) → mass w f ≤ mass w b
mass-mono {zero} w f b h = z≤n
mass-mono {suc n} w f b h = N.+-mono-≤ (term (f F.zero) (b F.zero) (w F.zero) (h F.zero))
  (mass-mono (λ i → w (F.suc i)) (λ i → f (F.suc i)) (λ i → b (F.suc i)) (λ i → h (F.suc i)))

failure-bound : ∀ {M : Set} {n} (equal : M → M → Bool) (same : ∀ m → equal m m ≡ true)
  (sent got : Fin n → M) (w : Fin n → ℕ) (bad : Fin n → Bool) →
  (∀ i → bad i ≡ false → got i ≡ sent i) →
  mass w (λ i → not (equal (got i) (sent i))) ≤ mass w bad
failure-bound equal same sent got w bad recovers = mass-mono w _ bad λ i good →
  cong not (trans (cong (λ m → equal m (sent i)) (recovers i good)) (same (sent i)))
