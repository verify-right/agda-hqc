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
open import HQC.Implementation using (support1; keypair; values; support2; deduplicate′; repair)

------------------------------------------------------------------------
-- Distinct lists.

Distinct : List ℕ → Set
Distinct [] = ⊤
Distinct (s ∷ ss) = member s ss ≡ false × Distinct ss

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

  -- Nothing below the bound is a member.
  member-above : ∀ x ss → All (suc x ≤_) ss → member x ss ≡ false
  member-above x [] [] = refl
  member-above x (s ∷ ss) (lt ∷ all) = cong₂ _∨_ (lt⇒≢ᵇ x s lt) (member-above x ss all)
    where
    lt⇒≢ᵇ : ∀ a b → suc a ≤ b → (a ≡ᵇ b) ≡ false
    lt⇒≢ᵇ zero (suc b) _ = refl
    lt⇒≢ᵇ (suc a) (suc b) (s≤s le) = lt⇒≢ᵇ a b le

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

  -- Entry j of a list read from position i lies in [i + j, n).
  Ranged : ℕ → List ℕ → Set
  Ranged i [] = ⊤
  Ranged i (s ∷ ss) = (i ≤ s × s < n) × Ranged (suc i) ss

  values-ranged : ∀ i ws → All (_< 2 ^ 32) ws → i + length ws ≤ n → Ranged i (values n i ws)
  values-ranged i [] [] _ = tt
  values-ranged i (x ∷ xs) (x< ∷ xs<) fits = (NP.m≤m+n i _ , below) , values-ranged (suc i) xs xs< (subst (_≤ n) (NP.+-suc i (length xs)) fits)
    where
    i<n : i < n
    i<n = NP.<-≤-trans (NP.m<m+n i (s≤s z≤n)) fits
    d = n ∸ i
    d>0 : 0 < d
    d>0 = NP.m<n⇒0<n∸m i<n
    quotient< : x * d / 2 ^ 32 < d
    quotient< = m<n*o⇒m/o<n (subst (x * d <_) (NP.*-comm (2 ^ 32) d) (NP.*-monoˡ-< d {{Data.Nat.Base.>-nonZero d>0}} x<))
    below : i + x * d / 2 ^ 32 < n
    below = subst (i + x * d / 2 ^ 32 <_) (NP.m+[n∸m]≡n (NP.<⇒≤ i<n)) (NP.+-monoʳ-< i quotient<)

  Within : ℕ → ℕ → Set
  Within i v = i ≤ v × v < n

  length-values : ∀ i ws → length (values n i ws) ≡ length ws
  length-values i [] = refl
  length-values i (x ∷ xs) = cong suc (length-values (suc i) xs)

  private
    lower : ∀ {i} {ss} → All (Within (suc i)) ss → All (Within i) ss
    lower = All.map (λ (le , lt) → NP.≤-trans (NP.n≤1+n _) le , lt)

  -- The output of the backward repair is distinct and in [i, n).
  deduplicate-good : ∀ i ss → Ranged i ss → i + length ss ≤ n →
    Distinct (deduplicate′ i ss) × All (Within i) (deduplicate′ i ss)
  deduplicate-good i [] tt _ = tt , []
  deduplicate-good i (s ∷ ss) ((i≤s , s<n) , r) fits =
    step (deduplicate-good (suc i) ss r (subst (_≤ n) (NP.+-suc i (length ss)) fits))
    where
    i<n : i < n
    i<n = NP.<-≤-trans (NP.m<m+n i (s≤s z≤n)) fits
    rest = deduplicate′ (suc i) ss
    step : Distinct rest × All (Within (suc i)) rest → Distinct (repair i s rest) × All (Within i) (repair i s rest)
    step (d , all) with member s rest in e
    ... | true = (member-above i rest (All.map proj₁ all) , d) , ((NP.≤-refl , i<n) ∷ lower all)
    ... | false = (e , d) , ((i≤s , s<n) ∷ lower all)

  support2-supports : ∀ ws → All (_< 2 ^ 32) ws → length ws ≤ n → Distinct (support2 n ws) × All (_< n) (support2 n ws)
  support2-supports ws b fits with deduplicate-good 0 (values n 0 ws) (values-ranged 0 ws b fits) (subst (_≤ n) (sym (length-values 0 ws)) fits)
  ... | d , all = d , All.map proj₂ all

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
