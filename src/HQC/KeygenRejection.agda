{-# OPTIONS --safe --without-K #-}
-- The accept step of the key-generation sampler (`vect_generate_random_support1`,
-- reference v5.1.0 `vector.c`): a 24-bit candidate c is kept when
-- c < T = k·n and then reduced to c mod n.
--
-- * `fibre`: every residue j < n has exactly k accepted preimages, given by
--   the bijection Fin k ≃ {c < k·n : c mod n = j}. So an accepted
--   candidate is uniform on [0, n) when c is uniform on [0, 2²⁴).
-- * `hqc1`, `hqc3`, `hqc5`: the reference thresholds are k·n with
--   k = 949, 467, 291, and (k+1)·n > 2²⁴, so T is the largest such multiple.
--
-- Not proved here: that Barrett reduction (`barrett_reduce`) equals c mod n,
-- and the duplicate-rejection loop (it yields uniform distinct supports
-- given uniform accepted residues).
module HQC.KeygenRejection where

open import Data.Nat.Base using (ℕ; suc; _*_; _^_; _<_; _>_)
open import Data.Nat.Properties using (_<?_)
open import Data.Fin.Base using (Fin; remQuot; combine)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂; uncurry)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)
open import Relation.Nullary.Decidable using (True; toWitness)

module _ (k n : ℕ) where

  -- c ↦ c mod n on accepted candidates (stdlib `remQuot`: c = q·n + r).
  residue : Fin (k * n) → Fin n
  residue c = proj₂ (remQuot {k} n c)

  Fibre : Fin n → Set
  Fibre j = Σ (Fin (k * n)) λ c → residue c ≡ j

  to : ∀ j → Fin k → Fibre j
  to j q = combine q j , cong proj₂ (remQuot-combine {k} {n} q j)

  from : ∀ j → Fibre j → Fin k
  from j (c , _) = proj₁ (remQuot {k} n c)

  from-to : ∀ j q → from j (to j q) ≡ q
  from-to j q = cong proj₁ (remQuot-combine {k} {n} q j)

  -- The fibre element is determined by its quotient; the proof component is
  -- compared only up to its first projection.
  to-from : ∀ j (f : Fibre j) → proj₁ (to j (from j f)) ≡ proj₁ f
  to-from j (c , refl) = combine-remQuot {k} n c

record Threshold (k n T : ℕ) : Set where
  field
    exact : T ≡ k * n
    maximal : suc k * n > 2 ^ 24

hqc1 : Threshold 949 17669 16767881
hqc1 = record { exact = refl ; maximal = toWitness {a? = 2 ^ 24 <? 950 * 17669} _ }
hqc3 : Threshold 467 35851 16742417
hqc3 = record { exact = refl ; maximal = toWitness {a? = 2 ^ 24 <? 468 * 35851} _ }
hqc5 : Threshold 291 57637 16772367
hqc5 = record { exact = refl ; maximal = toWitness {a? = 2 ^ 24 <? 292 * 57637} _ }
