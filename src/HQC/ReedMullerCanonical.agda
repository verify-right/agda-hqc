{-# OPTIONS --safe --without-K #-}
-- Compare nearest candidates by the residual at 0 and the unit vectors
-- (in coordinate order), using the first copy at each point. Two affine
-- functions agreeing on these d+1 points are equal. Their earliest
-- differing truth-table coordinate is always among these points.
module HQC.ReedMullerCanonical where

open import Data.Bool.Base using (Bool; false; true; _xor_)
open import Data.Nat.Base using (ℕ; suc; _+_; _≤_)
import Data.Nat.Properties as N
import Data.Product.Relation.Binary.Lex.NonStrict as Lex
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Base as V using ([]; _∷_)
open import Data.List.Base using (tabulate)
open import Data.List.Membership.Propositional using (lose)
open import Data.List.Membership.Propositional.Properties using (∈-tabulate⁺)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst₂; sym)
import HQC.ReedMuller as RM
open RM using (Block; Symbol; leaf; fork; phase)
open import HQC.MaximumLikelihood using (complete; symbols)
private
  order = Lex.×-totalOrder N.≤-decTotalOrder N.≤-totalOrder
  open import Data.List.Extrema order
  open import Relation.Binary.Bundles using (TotalOrder)

bit : Bool → ℕ
bit false = 0
bit true = 1

first : ∀ {d r} → Block d (suc r) → Bool
first (leaf (a ∷ _)) = a
first (fork l _) = first l

-- Gather the received bits once. The head at a fork is the sample
-- at the unit vector for the most significant slope coordinate.
samples : ∀ {d r} → Block d (suc r) → V.Vec Bool (suc d)
samples (leaf (a ∷ _)) = a ∷ []
samples (fork l r) = first r ∷ samples l

-- Append a less significant residual bit to the natural-number key.
rank : ∀ {d} → V.Vec Bool (suc d) → Symbol d → ℕ
rank (a ∷ []) ([] , c) = bit (a xor c)
rank (a ∷ rest) (h ∷ s , c) =
  let prefix = rank rest (s , c) in (prefix + prefix) + bit (a xor phase h c)

module Decision {d r} (w : Block d (suc r)) where
  private
    table = RM.spectrum w
    bits = samples w
    key = λ m → RM.score table m , rank bits m
    labels = tabulate (symbols d)

  decode : Symbol d
  decode = argmin key (V.replicate d false , false) labels

  minimal : ∀ m → TotalOrder._≤_ order (key decode) (key m)
  minimal m with complete d m
  ... | i , refl = f[argmin]≤v⁺ {f = key} _ labels
    (inj₂ (lose (∈-tabulate⁺ {f = symbols d} i) (TotalOrder.refl order)))

  nearest : ∀ m → RM.distance w decode ≤ RM.distance w m
  nearest m = subst₂ _≤_ (RM.spectrum-distance w decode) (RM.spectrum-distance w m) (lower (minimal m))
    where
    lower : ∀ {a b} → TotalOrder._≤_ order a b → proj₁ a ≤ proj₁ b
    lower (inj₁ (lt , _)) = lt
    lower (inj₂ (eq , _)) = N.≤-reflexive eq

  agrees-when-unique : (∀ m → RM.distance w m ≡ RM.distance w (RM.decode w) → m ≡ RM.decode w) →
    decode ≡ RM.decode w
  agrees-when-unique unique = unique decode (N.≤-antisym (nearest (RM.decode w)) (RM.nearest w decode))

module Example where
  tied : Block 0 2
  tied = leaf (true ∷ false ∷ [])

  canonical : Decision.decode tied ≡ ([] , true)
  canonical = refl

  current : RM.decode tied ≡ ([] , false)
  current = refl
