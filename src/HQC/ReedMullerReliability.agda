{-# OPTIONS --safe --without-K #-}
-- Threshold errors and erasures for a repeated first-order Reed–Muller
-- code. The reference decoder scores competitors with its Walsh spectrum.
module HQC.ReedMullerReliability where

open import Data.Nat.Base using (ℕ; suc; _≤_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (true; false; not)
open import Data.List.Base using (List; filter; tabulate)
open import Data.List.Membership.Propositional using (_∈_; lose)
open import Data.List.Membership.Propositional.Properties
open import Data.List.Extrema N.≤-totalOrder
open import Data.Maybe.Base as M using (Maybe)
open import Data.Product.Base using (_,_; proj₂)
open import Data.Sum.Base using (inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; subst; subst₂; trans; sym; cong)
open import Relation.Nullary.Decidable using (¬?)
import HQC.ReedMuller as RM
open RM using (Symbol; Block; encode; score; spectrum; distance; spectrum-distance)
open import HQC.MaximumLikelihood using (symbols; complete; _≟_)
open import HQC.TieFairness using (_⊞_; _⊕ˢ_; 0ˢ; ⊕-cancel; ⊕-zeroˡ; shift)
open import Coding.ReliabilityMargin

module BlockScores {d r} (w : Block d r) where
  private
    labels = tabulate (symbols d)
    listed : ∀ a → a ∈ labels
    listed a with complete d a
    ... | i , h = subst (_∈ labels) h (∈-tabulate⁺ {f = symbols d} i)

    other : Symbol d → Symbol d
    other (s , b) = s , not b

    different : ∀ a → other a ≢ a
    different (s , false) ()
    different (s , true) ()

    test = λ (a b : Symbol d) → ¬? (b ≟ a)
    rivals = λ a → filter (test a) labels
    metric = score (spectrum w)
    rival = λ a → argmin metric (other a) (rivals a)

    distinct : ∀ a → rival a ≢ a
    distinct a with argmin-sel metric (other a) (rivals a)
    ... | Data.Sum.Base.inj₁ h = λ e → different a (trans (sym h) e)
    ... | inj₂ h = proj₂ (∈-filter⁻ (test a) {xs = labels} h)

    least : ∀ a b → b ≢ a → distance w (rival a) ≤ distance w b
    least a b ne = subst₂ _≤_ (spectrum-distance w (rival a)) (spectrum-distance w b)
      (f[argmin]≤v⁺ {f = metric} (other a) (rivals a) (inj₂ (lose {P = λ v → metric v ≤ metric b} (∈-filter⁺ (test a) (listed b) ne) N.≤-refl)))

  profile : Distances (Symbol d)
  profile = record { dist = distance w ; winner = RM.decode w ; nearest = RM.nearest w
                   ; rival = rival ; different = distinct ; runner-up = least }

module Transmit {d r} (e : Block d r) (x : Symbol d) where
  private
    y = e ⊞ encode r x
    p = BlockScores.profile e
    q = BlockScores.profile y
    f = _⊕ˢ x
    keep-distance : ∀ a → distance y (f a) ≡ distance e a
    keep-distance a = trans (shift e x (f a)) (cong (distance e) (⊕-cancel a x))
  module Law = Relabel _≟_ p q f f (λ a → ⊕-cancel a x) (λ a → ⊕-cancel a x) keep-distance

  margin-zero : Distances.margin q x ≡ Distances.margin p 0ˢ
  margin-zero = trans (cong (Distances.margin q) (sym (⊕-zeroˡ x))) (Law.translated-margin 0ˢ)

  block-cost-bound : ∀ t → cost _≟_ x (Distances.partial q (suc t)) ≤ envelope t (Distances.margin p 0ˢ)
  block-cost-bound t = subst (λ g → cost _≟_ x (Distances.partial q (suc t)) ≤ envelope t g)
    margin-zero (margin-bound _≟_ q t x)

  hard-cost-bound : cost _≟_ x (M.just (RM.decode y)) ≤ hard-envelope _≟_ p (Distances.margin p 0ˢ)
  hard-cost-bound = subst (λ g → cost _≟_ x (M.just (RM.decode y)) ≤ hard-envelope _≟_ p g)
    margin-zero (hard-bound _≟_ q x)

-- A weight-one error against two repeated bits has no strictly closer
-- competitor. At threshold zero the least-symbol tie rule loses on one
-- of the two transmitted messages. Any positive threshold erases it.
module TieExample where
  open import Data.Vec.Base using ([]; _∷_)
  open import Data.Integer.Base using (0ℤ)
  e : Block 0 2
  e = RM.leaf (true ∷ false ∷ [])
  one : Symbol 0
  one = [] , true
  y = e ⊞ encode 2 one
  tied : Distances.margin (BlockScores.profile e) 0ˢ ≡ 0ℤ
  tied = refl
  hard-loss : cost _≟_ one (M.just (RM.decode y)) ≡ 2
  hard-loss = refl
  erased : Distances.partial (BlockScores.profile y) 1 ≡ M.nothing
  erased = refl
