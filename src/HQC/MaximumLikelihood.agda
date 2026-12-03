{-# OPTIONS --safe --without-K #-}
-- The Reed–Muller block decoder as a proved nearest-codeword decoder, and
-- its failure bound for arbitrary error distributions. A block is read as
-- a bit vector (`flatten`); its RM distance to a symbol is the Hamming
-- distance to the flattened codeword (`distance-flatten`). With the
-- enumeration of symbols (`symbols`, `complete`) and `ReedMuller.nearest`,
-- agda-coding-theory's `Symbols.failure-bound` gives
--
--   Pr[decode ≠ sent] ≤ Σ_a Pr[a ≠ sent ∧ 2|e ∧ (c_sent ⊕ c_a)| ≥ |c_sent ⊕ c_a|].
module HQC.MaximumLikelihood where

open import Data.Bool.Base using (Bool; true; false; _xor_)
import Data.Bool.Properties as BP
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_; splitAt)
import Data.Fin.Properties as FP
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_)
import Data.Product.Properties as PP
open import Data.Vec.Base using (Vec; []; _∷_; _++_; replicate; zipWith)
import Data.Vec.Properties as VP
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
import HQC.ReedMuller as RM
open import HQC.ReedMuller using (Cube; leaf; fork; Block; Symbol; phase)
open import Coding.HammingDistance BP._≟_ as HD using ()

------------------------------------------------------------------------
-- Blocks as bit vectors.

size : ℕ → ℕ → ℕ
size zero r = r
size (suc d) r = size d r + size d r

flatten : ∀ {d r} → Block d r → Vec Bool (size d r)
flatten (leaf as) = as
flatten (fork l r) = flatten l ++ flatten r

private
  distance-++ : ∀ {m n} (a c : Vec Bool m) (b e : Vec Bool n) → HD.distance (a ++ b) (c ++ e) ≡ HD.distance a c + HD.distance b e
  distance-++ [] [] b e = refl
  distance-++ (x ∷ a) (y ∷ c) b e = trans (cong (HD.miss x y +_) (distance-++ a c b e)) (sym (Data.Nat.Properties.+-assoc (HD.miss x y) _ _))
    where import Data.Nat.Properties

  errors-replicate : ∀ {r} (as : Vec Bool r) c → RM.errors as c ≡ HD.distance as (replicate r c)
  errors-replicate [] c = refl
  errors-replicate (a ∷ as) c = cong₂ _+_ (miss a c) (errors-replicate as c)
    where
    miss : ∀ a c → RM.miss a c ≡ HD.miss a c
    miss false false = refl
    miss false true = refl
    miss true false = refl
    miss true true = refl

-- The RM distance is the Hamming distance of the flattened words.
distance-flatten : ∀ {d r} (w : Block d r) (m : Symbol d) → RM.distance w m ≡ HD.distance (flatten w) (flatten (RM.encode r m))
distance-flatten {r = r} (leaf as) ([] , c) = errors-replicate as c
distance-flatten {r = r} (fork l w) (h ∷ s , c) = trans (cong₂ _+_ (distance-flatten l (s , c)) (distance-flatten w (s , phase h c)))
  (sym (distance-++ (flatten l) (flatten (RM.encode r (s , c))) (flatten w) (flatten (RM.encode r (s , phase h c)))))

-- The RM decoder returns a nearest flattened codeword.
nearest : ∀ {d r} (w : Block d r) m →
  HD.distance (flatten w) (flatten (RM.encode r (RM.decode w))) ≤ HD.distance (flatten w) (flatten (RM.encode r m))
nearest w m = subst₂ _≤_ (distance-flatten w (RM.decode w)) (distance-flatten w m) (RM.nearest w m)
  where open import Relation.Binary.PropositionalEquality using (subst₂)

------------------------------------------------------------------------
-- Enumerating symbols.

count : ℕ → ℕ
count zero = 2
count (suc d) = count d + count d

symbols : ∀ d → Fin (count d) → Symbol d
symbols zero i with splitAt 1 i
... | inj₁ _ = [] , false
... | inj₂ _ = [] , true
symbols (suc d) i with splitAt (count d) i
... | inj₁ j = let s , c = symbols d j in false ∷ s , c
... | inj₂ j = let s , c = symbols d j in true ∷ s , c

complete : ∀ d (m : Symbol d) → Σ (Fin (count d)) (λ k → symbols d k ≡ m)
complete zero ([] , false) = Fin.zero , refl
complete zero ([] , true) = Fin.suc Fin.zero , refl
complete (suc d) (false ∷ s , c) with complete d (s , c)
... | j , eq = j ↑ˡ count d , left j eq
  where
  left : ∀ j → symbols d j ≡ (s , c) → symbols (suc d) (j ↑ˡ count d) ≡ (false ∷ s , c)
  left j eq rewrite FP.splitAt-↑ˡ (count d) j (count d) | eq = refl
complete (suc d) (true ∷ s , c) with complete d (s , c)
... | j , eq = count d ↑ʳ j , right j eq
  where
  right : ∀ j → symbols d j ≡ (s , c) → symbols (suc d) (count d ↑ʳ j) ≡ (true ∷ s , c)
  right j eq rewrite FP.splitAt-↑ʳ (count d) (count d) j | eq = refl

_≟_ : ∀ {d} → DecidableEquality (Symbol d)
_≟_ = PP.≡-dec (VP.≡-dec BP._≟_) BP._≟_

------------------------------------------------------------------------
-- Block decoding failure.

private
  xor-cancel : ∀ {n} (c v : Vec Bool n) → zipWith _xor_ c (zipWith _xor_ c v) ≡ v
  xor-cancel [] [] = refl
  xor-cancel (false ∷ c) (x ∷ v) = cong (x ∷_) (xor-cancel c v)
  xor-cancel (true ∷ c) (false ∷ v) = cong (false ∷_) (xor-cancel c v)
  xor-cancel (true ∷ c) (true ∷ v) = cong (true ∷_) (xor-cancel c v)

open import Algebra.Bundles using (CommutativeSemiring)
import Probability.Order as PO

module Failure {c ℓ} (R : CommutativeSemiring c ℓ) {ℓ′} (O : PO.Ordered R ℓ′) (d r : ℕ) where
  open import Data.Bool.Base using (not)
  open import Relation.Nullary.Decidable using (does)
  open import Probability.Weights R using (Weights; Pr; sum)
  open PO.Properties R O using (Nonneg)
  open PO.Ordered O using () renaming (_≤_ to _≼_)
  import Coding.NearestNeighbourFailure R O as NN

  word : Symbol d → Vec Bool (size d r)
  word m = flatten (RM.encode r m)

  module S = NN.Symbols _≟_ (symbols d) (complete d) word flatten RM.decode nearest

  -- The error pattern of a received block relative to the sent symbol.
  error : Symbol d → Block d r → Vec Bool (size d r)
  error m w = zipWith _xor_ (word m) (flatten w)

  -- For any weights on outcomes ω, each with a sent symbol and a received
  -- block: Pr[RM decoding fails] ≤ Σ_a Pr[competitor a is at least as close].
  block-failure : ∀ {N} {w : Weights N} → Nonneg w → (sent : Fin N → Symbol d) (blocks : Fin N → Block d r) →
    Pr w (λ ω → not (does (RM.decode (blocks ω) ≟ sent ω)))
      ≼ sum (λ k → Pr w (S.competes sent (λ ω → error (sent ω) (blocks ω)) k))
  block-failure nn sent blocks = S.failure-bound nn sent blocks (λ ω → error (sent ω) (blocks ω))
    (λ ω → sym (xor-cancel (word (sent ω)) (flatten (blocks ω))))
