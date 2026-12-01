{-# OPTIONS --safe --without-K #-}
-- Two conventions for the Reed–Solomon moment window: HQC.Magnitudes uses
-- the moments 1, …, s and agda-finite-fourier's Vandermonde recovery uses
-- 0, …, s − 1. On the same error pattern both recover the same magnitude.
module HQC.WindowConventions where

open import HQC.Byte
open import HQC.Field using (ring)
import HQC.Magnitudes as RS
open import HQC.Moments using (moment; _^_)
open import Algebra.Bundles using (module CommutativeRing)
private module R = CommutativeRing ring
import Fourier.Vandermonde ring as V
import Polynomial.Newton ring as Newton
open import Data.Nat.Base using (ℕ; suc)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Fin.Base as F using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong₂)

moment-check : ∀ {s} (xs as : Vec Byte s) h → moment xs as h ≡ V.check xs (lookup as) h
moment-check [] [] h = refl
moment-check (x ∷ xs) (a ∷ as) h = cong₂ _⊕_ (R.*-comm a (x ^ h)) (moment-check xs as h)

-- The two solvers recover the same amplitude when given their respective
-- moment windows for one word. Only the positive-window solver needs xᵢ ≠ 0.
same-amplitude : ∀ {s} (xs as : Vec Byte s) (units : Newton.Units xs) i → lookup xs i ≢ 0𝔽 →
  RS.recover xs units (λ j → moment xs as (suc (F.toℕ j))) i ≡
  V.recover xs units (λ j → moment xs as (F.toℕ j)) i
same-amplitude xs as units i nz = trans (RS.recover-magnitude xs as units _ (λ j → refl) i nz)
  (sym (V.recover-correct xs units (lookup as) _ (λ j → moment-check xs as (F.toℕ j)) i))
