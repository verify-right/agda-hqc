{-# OPTIONS --safe --without-K #-}
-- A complete finite enumeration of colour-count profiles.
module HQC.FinalNoiseProfileEnumeration where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
import Probability.Weights N.+-*-commutativeSemiring as W
import Data.Bool.Properties as BP
open import Data.Fin.Base as F using (Fin)
import Data.Fin.Properties as FP
open import Data.List.Base using (List; map)
import Data.Vec.Base as V
import Data.Vec.Properties as VP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary.Decidable using (does)
open import Probability.FixedWeight using (Vector; tail; count; count-map; count-cong)
open import Probability.Colours using (part; same; Match)
import Probability.Finite as P
open import HQC.FinalNoiseProfile using (matched-parts; match-from-parts)

module Enumeration {m n : ℕ} (col : Fin n → Fin m) where
  Profile = V.Vec (Fin (suc n)) m
  profile-finite = P.vectors≡ (P.fin (suc n)) m
  module PF = P.Finite profile-finite

  part-bound : ∀ {q} (paint : Fin q → Fin m) (v : Vector q) i → part paint v i ≤ q
  part-bound {zero} paint v i = z≤n
  part-bound {suc q} paint v i with v F.zero | same (paint F.zero) i
  ... | false | false = N.m≤n⇒m≤1+n (part-bound (λ x → paint (F.suc x)) (tail v) i)
  ... | false | true = N.m≤n⇒m≤1+n (part-bound (λ x → paint (F.suc x)) (tail v) i)
  ... | true | false = N.m≤n⇒m≤1+n (part-bound (λ x → paint (F.suc x)) (tail v) i)
  ... | true | true = s≤s (part-bound (λ x → paint (F.suc x)) (tail v) i)

  encode : Vector n → Profile
  encode v = V.tabulate (λ i → F.fromℕ< (s≤s (part-bound col v i)))

  decode : Profile → Fin m → ℕ
  decode κ i = F.toℕ (V.lookup κ i)

  encode-part : ∀ v i → decode (encode v) i ≡ part col v i
  encode-part v i = trans (cong F.toℕ (VP.lookup∘tabulate (λ j → F.fromℕ< (s≤s (part-bound col v j))) i))
    (FP.toℕ-fromℕ< (s≤s (part-bound col v i)))

  match-to-equal : ∀ v κ → Match col (decode κ) v ≡ true → encode v ≡ κ
  match-to-equal v κ hit = trans (sym (VP.tabulate∘lookup (encode v)))
    (trans (VP.tabulate-cong (λ i → FP.toℕ-injective (trans (encode-part v i) (matched-parts col (decode κ) v hit i))))
      (VP.tabulate∘lookup κ))

  equal-to-match : ∀ v κ → encode v ≡ κ → Match col (decode κ) v ≡ true
  equal-to-match v κ eq = match-from-parts col (decode κ) v
    (λ i → trans (sym (encode-part v i)) (cong (λ z → decode z i) eq))

  test : ∀ b → does (b BP.≟ true) ≡ b
  test false = refl
  test true = refl

  same-test : ∀ v κ → Match col (decode κ) v ≡ does (encode v PF.≟ κ)
  same-test v κ = trans (sym (test (Match col (decode κ) v)))
    (P.same-does (match-to-equal v κ) (equal-to-match v κ)
      (Match col (decode κ) v BP.≟ true) (encode v PF.≟ κ))

  profiles : List (Fin m → ℕ)
  profiles = map decode PF.elements

  complete : ∀ v → count (λ κ → Match col κ v) profiles ≡ 1
  complete v = trans (count-map (λ κ → Match col κ v) decode PF.elements)
    (trans (count-cong (same-test v) PF.elements) (PF.once (encode v)))

  -- Exact global fixed-weight profile sum for any profile-measurable event.
  exact-shell-sum : ∀ e (event : Vector n → Bool) (outcome : (Fin m → ℕ) → Bool) →
    (∀ κ v → Match col κ v ≡ true → event v ≡ outcome κ) →
    count (λ v → (Probability.FixedWeight.weight v Data.Nat.Base.≡ᵇ e) Data.Bool.Base.∧ event v)
      (Probability.FixedWeight.vectors n) ≡
    Probability.FixedWeight.total (λ κ →
      if (W.sum κ Data.Nat.Base.≡ᵇ e) Data.Bool.Base.∧ outcome κ then
        Probability.Colours.prod (λ i → Probability.FixedWeight.choose (Probability.Colours.size col i) (κ i))
      else 0) profiles
  exact-shell-sum e event outcome fixed = HQC.FinalNoiseProfile.shell-profile-sum
    col profiles e event outcome complete fixed

  exact-weighted-shell-sum : ∀ e (value : Vector n → ℕ) (profile-value : (Fin m → ℕ) → ℕ) →
    (∀ κ v → Match col κ v ≡ true → value v ≡ profile-value κ) →
    Probability.FixedWeight.total (λ v → if Probability.FixedWeight.weight v Data.Nat.Base.≡ᵇ e then value v else 0)
      (Probability.FixedWeight.vectors n) ≡
    Probability.FixedWeight.total (λ κ →
      (if W.sum κ Data.Nat.Base.≡ᵇ e then
        Probability.Colours.prod (λ i → Probability.FixedWeight.choose (Probability.Colours.size col i) (κ i)) else 0)
      Data.Nat.Base.* profile-value κ) profiles
  exact-weighted-shell-sum e value profile-value fixed = HQC.FinalNoiseProfile.shell-profile-weighted-sum
    col profiles e value profile-value complete fixed
