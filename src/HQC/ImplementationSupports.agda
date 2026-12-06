{-# OPTIONS --safe --without-K #-}
-- Supports produced by the executable samplers are lists of distinct
-- positions below n (`keypair-supports`, `support2-supports`). For such a
-- list s, the ring word `Sparse.expand` (parity of occurrences) is the
-- membership function of s (`expand-member`), so the executable product,
-- `Sparse.multiply` and the spec vectors of the samplers describe the
-- same words.
module HQC.ImplementationSupports where

import Data.Nat.Base
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _/_; _%_; _^_; _<_; _≤_; _≡ᵇ_; _<ᵇ_; NonZero; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (m%n<n; m<n*o⇒m/o<n)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_; _xor_)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
import Data.Fin.Base as F
open import Data.Fin.Properties using (toℕ-fromℕ<)
open import Data.List.Base as L using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Probability.FloydSupport using (member)
import Probability.FloydSupport as FS
import Probability.FloydLemire as FL
open import HQC.ImplementationSamplers using (module Encryption)
open import HQC.Implementation using (support1; keypair; support2; deduplicate′-spec)

------------------------------------------------------------------------
-- Distinct lists.

open FS using (Distinct) public

-- A property of the value of a `just`.
OnJust : ∀ {A : Set} → (A → Set) → Maybe A → Set
OnJust P nothing = ⊤
OnJust P (just a) = P a

private
  ≡ᵇ⇒≡ : ∀ a b → (a ≡ᵇ b) ≡ true → a ≡ b
  ≡ᵇ⇒≡ zero zero e = refl
  ≡ᵇ⇒≡ (suc a) (suc b) e = cong suc (≡ᵇ⇒≡ a b e)

  ≡ᵇ-refl : ∀ a → (a ≡ᵇ a) ≡ true
  ≡ᵇ-refl zero = refl
  ≡ᵇ-refl (suc a) = ≡ᵇ-refl a


  ∧-true : ∀ {a b} → a ∧ b ≡ true → a ≡ true × b ≡ true
  ∧-true {true} {true} e = refl , refl

  not-true : ∀ {a} → not a ≡ true → a ≡ false
  not-true {false} e = refl

------------------------------------------------------------------------
-- Key generation.

module KeygenSupports (n : ℕ) .{{nz : NonZero n}} (T : ℕ) where

  Good : List ℕ → Set
  Good s = Distinct s × All (_< n) s

  support1-good : ∀ m chosen cs → Good chosen → OnJust (λ r → Good (proj₁ r)) (support1 n T m chosen cs)
  support1-good zero chosen cs g = g
  support1-good (suc m) chosen [] g = tt
  support1-good (suc m) chosen (c ∷ cs) (d , b) with (c <ᵇ T) ∧ not (member (c % n) chosen) in e
  ... | true = support1-good m (c % n ∷ chosen) cs ((not-true (proj₂ (∧-true e)) , d) , (m%n<n c n ∷ b))
  ... | false = support1-good (suc m) chosen cs (d , b)

  keypair-supports : ∀ ω cs → OnJust (λ (y , x) → Good y × Good x) (keypair n T ω cs)
  keypair-supports ω cs with support1 n T ω [] cs | support1-good ω [] cs (tt , [])
  ... | nothing | _ = tt
  ... | just (y , rest) | gy with support1 n T ω [] rest | support1-good ω [] rest (tt , [])
  ...   | nothing | _ = tt
  ...   | just (x , _) | gx = gy , gx

------------------------------------------------------------------------
-- Encryption.

module EncryptionSupports (n : ℕ) .{{nz : NonZero n}} where
  open Encryption using (words; values-spec)
  open FL (2 ^ 32) using (Words; choices)

  -- A list of 32-bit words as random words.
  toWords : ∀ ws → All (_< 2 ^ 32) ws → Words (length ws)
  toWords [] [] = tt
  toWords (w ∷ ws) (lt ∷ b) = fromℕ< lt , toWords ws b

  words-toWords : ∀ ws b → words (toWords ws b) ≡ ws
  words-toWords [] [] = refl
  words-toWords (w ∷ ws) (lt ∷ b) = cong₂ _∷_ (toℕ-fromℕ< lt) (words-toWords ws b)

  -- `support2` is Floyd's array (`FloydSupport.support`), whose entries are
  -- distinct and in range (`support-distinct`, `support-range`).
  support2-supports : ∀ ws → All (_< 2 ^ 32) ws → length ws ≤ n → Distinct (support2 n ws) × All (_< n) (support2 n ws)
  support2-supports ws b fits =
    subst (λ s → Distinct s × All (_< n) s) (sym is-floyd)
      (FS.support-distinct 0 k r cs , All.map (λ (_ , lt) → subst (_ <_) (sym e) lt) (FS.support-range 0 k r cs))
    where
    k = length ws
    r = n ∸ k
    e : n ≡ 0 + (k + r)
    e = sym (NP.m+[n∸m]≡n fits)
    cs = choices k r (toWords ws b)
    is-floyd : support2 n ws ≡ FS.support 0 k r cs
    is-floyd = trans (cong (support2 n) (sym (words-toWords ws b)))
      (trans (deduplicate′-spec 0 _) (cong (FS.deduplicate 0) (values-spec n 0 k r (toWords ws b) e)))

------------------------------------------------------------------------
-- Ring words of supports.

module Words (predN : ℕ) where
  import HQC.Sparse predN as S
  open import Coding.Binary using (delta)

  toFins : ∀ s → All (_< suc predN) s → List (Fin (suc predN))
  toFins [] [] = []
  toFins (t ∷ s) (t< ∷ b) = fromℕ< t< ∷ toFins s b

  toℕ-toFins : ∀ s b → L.map toℕ (toFins s b) ≡ s
  toℕ-toFins [] [] = refl
  toℕ-toFins (t ∷ s) (t< ∷ b) = cong₂ _∷_ (toℕ-fromℕ< t<) (toℕ-toFins s b)

  private
    delta-≡ᵇ : ∀ {m} (t j : Fin m) → delta t j ≡ (toℕ j ≡ᵇ toℕ t)
    delta-≡ᵇ F.zero F.zero = refl
    delta-≡ᵇ F.zero (F.suc j) = refl
    delta-≡ᵇ (F.suc t) F.zero = refl
    delta-≡ᵇ (F.suc t) (F.suc j) = delta-≡ᵇ t j

  -- For a distinct list, parity of occurrences is membership.
  expand-member : ∀ s b → Distinct s → ∀ j → S.expand (toFins s b) j ≡ member (toℕ j) s
  expand-member [] [] tt j = refl
  expand-member (t ∷ s) (t< ∷ b) (fresh , d) j
    rewrite delta-≡ᵇ (fromℕ< t<) j | toℕ-fromℕ< t< | expand-member s b d j with toℕ j ≡ᵇ t in e
  ... | true rewrite ≡ᵇ⇒≡ (toℕ j) t e | fresh = refl
  ... | false = refl
