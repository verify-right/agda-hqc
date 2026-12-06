{-# OPTIONS --safe --without-K #-}
-- Two-way ties of the Reed–Muller decoder fail for exactly half of the
-- sent symbols.
--
-- `ReedMuller.decode` returns the least nearest symbol in the
-- lexicographic order `before` (`ReedMuller.decode-least`). Symbols form
-- the group 𝔽₂^(d+1) under ⊕, and the code is linear: the distance from
-- e ⊕ c(x) to c(m) is the distance from e to c(m ⊕ x) (`shift`).
--
-- If 0 is the only nearest symbol of an error block e, every sent symbol
-- is decoded correctly (`unique`).
--
-- Let e be an error block whose nearest symbols are exactly 0 and a ≠ 0.
-- For the sent symbol x, the nearest symbols of e ⊕ c(x) are x and x ⊕ a,
-- so decoding succeeds iff x comes before x ⊕ a (`correct-iff`). For
-- a ≠ 0 that holds for exactly half of all x (`half`): x and x ⊕ a differ
-- first at the first nonzero bit of a. Hence (`two-way-tie`) exactly
-- 2^d of the 2^(d+1) sent symbols are decoded correctly. Averaged over a
-- uniform sent symbol, the deterministic decoder fails on a two-way tie
-- with probability exactly 1/2, the rate of uniform tie-breaking
-- (agda-coding-theory `TieBound.halves`). Ties among three or more
-- symbols need not be fair in this sense.
module HQC.TieFairness where

open import Data.Bool.Base using (Bool; true; false; not; _xor_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _^_)
import Data.Nat.Properties as N
open import Data.Vec.Base using (Vec; []; _∷_; zipWith; replicate)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import HQC.ReedMuller
open import HQC.MaximumLikelihood using (_≟_)

------------------------------------------------------------------------
-- The group of symbols.

_⊕ˢ_ : ∀ {d} → Symbol d → Symbol d → Symbol d
(s , b) ⊕ˢ (u , c) = zipWith _xor_ s u , b xor c

0ˢ : ∀ {d} → Symbol d
0ˢ {d} = replicate d false , false

private
  xor-assoc : ∀ a b c → (a xor b) xor c ≡ a xor (b xor c)
  xor-assoc false b c = refl
  xor-assoc true false c = refl
  xor-assoc true true false = refl
  xor-assoc true true true = refl

  xor-self : ∀ a → a xor a ≡ false
  xor-self false = refl
  xor-self true = refl

  xor-comm : ∀ a b → a xor b ≡ b xor a
  xor-comm false false = refl
  xor-comm false true = refl
  xor-comm true false = refl
  xor-comm true true = refl

  xor-false : ∀ a → a xor false ≡ a
  xor-false false = refl
  xor-false true = refl

⊕-assoc : ∀ {d} (x y z : Symbol d) → (x ⊕ˢ y) ⊕ˢ z ≡ x ⊕ˢ (y ⊕ˢ z)
⊕-assoc ([] , b) ([] , c) ([] , e) = cong ([] ,_) (xor-assoc b c e)
⊕-assoc (h ∷ s , b) (k ∷ u , c) (l ∷ v , e) =
  cong₂ (λ hd p → (hd ∷ proj₁ p) , proj₂ p) (xor-assoc h k l) (⊕-assoc (s , b) (u , c) (v , e))

⊕-self : ∀ {d} (x : Symbol d) → x ⊕ˢ x ≡ 0ˢ
⊕-self ([] , b) = cong ([] ,_) (xor-self b)
⊕-self (h ∷ s , b) = cong₂ (λ hd p → (hd ∷ proj₁ p) , proj₂ p) (xor-self h) (⊕-self (s , b))

⊕-zero : ∀ {d} (x : Symbol d) → x ⊕ˢ 0ˢ ≡ x
⊕-zero ([] , b) = cong ([] ,_) (xor-false b)
⊕-zero (h ∷ s , b) = cong₂ (λ hd p → (hd ∷ proj₁ p) , proj₂ p) (xor-false h) (⊕-zero (s , b))

⊕-zeroˡ : ∀ {d} (x : Symbol d) → 0ˢ ⊕ˢ x ≡ x
⊕-zeroˡ ([] , b) = refl
⊕-zeroˡ (h ∷ s , b) = cong (λ p → (h ∷ proj₁ p) , proj₂ p) (⊕-zeroˡ (s , b))

⊕-comm : ∀ {d} (x y : Symbol d) → x ⊕ˢ y ≡ y ⊕ˢ x
⊕-comm ([] , b) ([] , c) = cong ([] ,_) (xor-comm b c)
⊕-comm (h ∷ s , b) (k ∷ u , c) = cong₂ (λ hd p → (hd ∷ proj₁ p) , proj₂ p) (xor-comm h k) (⊕-comm (s , b) (u , c))

-- (x ⊕ y) ⊕ y = x.
⊕-cancel : ∀ {d} (x y : Symbol d) → (x ⊕ˢ y) ⊕ˢ y ≡ x
⊕-cancel x y = trans (⊕-assoc x y y) (trans (cong (x ⊕ˢ_) (⊕-self y)) (⊕-zero x))

-- x ⊕ a = x forces a = 0.
⊕-fixed : ∀ {d} (x a : Symbol d) → x ⊕ˢ a ≡ x → a ≡ 0ˢ
⊕-fixed ([] , false) ([] , false) _ = refl
⊕-fixed ([] , true) ([] , false) _ = refl
⊕-fixed ([] , false) ([] , true) ()
⊕-fixed ([] , true) ([] , true) ()
⊕-fixed (false ∷ s , b) (false ∷ u , c) e = cong (λ p → (false ∷ proj₁ p) , proj₂ p) (⊕-fixed (s , b) (u , c) (cong tl e))
  where tl : Symbol _ → Symbol _
        tl (_ ∷ s , b) = s , b
⊕-fixed (true ∷ s , b) (false ∷ u , c) e = cong (λ p → (false ∷ proj₁ p) , proj₂ p) (⊕-fixed (s , b) (u , c) (cong tl e))
  where tl : Symbol _ → Symbol _
        tl (_ ∷ s , b) = s , b
⊕-fixed (false ∷ s , b) (true ∷ u , c) ()
⊕-fixed (true ∷ s , b) (true ∷ u , c) ()

------------------------------------------------------------------------
-- Linearity of the code.

-- Coordinatewise ⊕ of blocks.
_⊞_ : ∀ {d r} → Block d r → Block d r → Block d r
_⊞_ = zip (zipWith _xor_)

private
  miss-xor : ∀ a b c → miss (a xor b) c ≡ miss a (c xor b)
  miss-xor false false c = cong (miss false) (sym (xor-false c))
  miss-xor true false c = cong (miss true) (sym (xor-false c))
  miss-xor false true false = refl
  miss-xor false true true = refl
  miss-xor true true false = refl
  miss-xor true true true = refl

  errors-xor : ∀ {r} (as : Vec Bool r) b c → errors (zipWith _xor_ as (replicate r b)) c ≡ errors as (c xor b)
  errors-xor [] b c = refl
  errors-xor (a ∷ as) b c = cong₂ _+_ (miss-xor a b c) (errors-xor as b c)

  phase-xor : ∀ h k b c → phase h b xor phase k c ≡ phase (h xor k) (b xor c)
  phase-xor false false false false = refl
  phase-xor false false false true = refl
  phase-xor false false true false = refl
  phase-xor false false true true = refl
  phase-xor false true false false = refl
  phase-xor false true false true = refl
  phase-xor false true true false = refl
  phase-xor false true true true = refl
  phase-xor true false false false = refl
  phase-xor true false false true = refl
  phase-xor true false true false = refl
  phase-xor true false true true = refl
  phase-xor true true false false = refl
  phase-xor true true false true = refl
  phase-xor true true true false = refl
  phase-xor true true true true = refl

-- d(e ⊕ c(x), c(m)) = d(e, c(m ⊕ x)).
shift : ∀ {d r} (e : Block d r) (x m : Symbol d) → distance (e ⊞ encode r x) m ≡ distance e (m ⊕ˢ x)
shift {r = r} (leaf as) ([] , b) ([] , c) = errors-xor as b c
shift {r = r} (fork l v) (h ∷ s , b) (k ∷ u , c) = cong₂ _+_
  (shift l (s , b) (u , c))
  (trans (shift v (s , phase h b) (u , phase k c)) (cong (λ p → distance v (zipWith _xor_ u s , p)) (phase-xor k h c b)))

------------------------------------------------------------------------
-- The lexicographic order.

before-asym : ∀ {d} (x y : Symbol d) → before x y ≡ true → before y x ≡ false
before-asym ([] , false) ([] , true) _ = refl
before-asym (false ∷ s , b) (false ∷ u , c) lt = before-asym (s , b) (u , c) lt
before-asym (false ∷ s , b) (true ∷ u , c) _ = refl
before-asym (true ∷ s , b) (true ∷ u , c) lt = before-asym (s , b) (u , c) lt

-- Distinct symbols are comparable.
before-total : ∀ {d} (x y : Symbol d) → x ≢ y → before x y ≡ true ⊎ before y x ≡ true
before-total ([] , false) ([] , false) ne = ⊥-elim (ne refl)
before-total ([] , false) ([] , true) ne = inj₁ refl
before-total ([] , true) ([] , false) ne = inj₂ refl
before-total ([] , true) ([] , true) ne = ⊥-elim (ne refl)
before-total (false ∷ s , b) (false ∷ u , c) ne = before-total (s , b) (u , c) (λ e → ne (cong (λ p → (false ∷ proj₁ p) , proj₂ p) e))
before-total (false ∷ s , b) (true ∷ u , c) ne = inj₁ refl
before-total (true ∷ s , b) (false ∷ u , c) ne = inj₂ refl
before-total (true ∷ s , b) (true ∷ u , c) ne = before-total (s , b) (u , c) (λ e → ne (cong (λ p → (true ∷ proj₁ p) , proj₂ p) e))

------------------------------------------------------------------------
-- Counting symbols.

ind : Bool → ℕ
ind false = 0
ind true = 1

-- #{x : f x}, over all 2^(d+1) symbols.
tally : ∀ {d} → (Symbol d → Bool) → ℕ
tally {zero} f = ind (f ([] , false)) + ind (f ([] , true))
tally {suc d} f = tally (λ p → f (false ∷ proj₁ p , proj₂ p)) + tally (λ p → f (true ∷ proj₁ p , proj₂ p))

tally-cong : ∀ {d} {f g : Symbol d → Bool} → (∀ x → f x ≡ g x) → tally f ≡ tally g
tally-cong {zero} h = cong₂ _+_ (cong ind (h _)) (cong ind (h _))
tally-cong {suc d} h = cong₂ _+_ (tally-cong (λ p → h (false ∷ proj₁ p , proj₂ p))) (tally-cong (λ p → h (true ∷ proj₁ p , proj₂ p)))

tally-true : ∀ d → tally {d} (λ _ → true) ≡ 2 ^ suc d
tally-true zero = refl
tally-true (suc d) = trans (cong₂ _+_ (tally-true d) (tally-true d)) (sym (cong (2 ^ suc d +_) (N.+-identityʳ (2 ^ suc d))))

tally-false : ∀ d → tally {d} (λ _ → false) ≡ 0
tally-false zero = refl
tally-false (suc d) = cong₂ _+_ (tally-false d) (tally-false d)

-- For a ≠ 0, exactly half of all x come before x ⊕ a.
half : ∀ {d} (a : Symbol d) → a ≢ 0ˢ → tally (λ x → before x (x ⊕ˢ a)) ≡ 2 ^ d
half ([] , false) ne = ⊥-elim (ne refl)
half ([] , true) ne = refl
half {suc d} (true ∷ s , b) ne = trans (cong₂ _+_ (tally-true d) (tally-false d)) (N.+-identityʳ _)
half {suc d} (false ∷ s , b) ne = trans (cong₂ _+_ (half (s , b) ne′) (half (s , b) ne′)) (cong (2 ^ d +_) (sym (N.+-identityʳ (2 ^ d))))
  where ne′ = λ e → ne (cong (λ p → (false ∷ proj₁ p) , proj₂ p) e)

------------------------------------------------------------------------
-- Nearest symbols after a shift.

-- An error block e that is at least as close to c(0) as to every c(m).
module Nearest {d r} (e : Block d r) (closest : ∀ m → distance e 0ˢ ≤ distance e m) (x : Symbol d) where
  y = e ⊞ encode r x
  D = decode y

  at-x : distance y x ≡ distance e 0ˢ
  at-x = trans (shift e x x) (cong (distance e) (⊕-self x))

  -- D ⊕ x is a nearest symbol of e.
  at-D : distance e (D ⊕ˢ x) ≡ distance e 0ˢ
  at-D = N.≤-antisym (subst (_≤ distance e 0ˢ) (shift e x D) (subst (distance y D ≤_) at-x (nearest y x)))
    (closest (D ⊕ˢ x))

  dist-D : distance y D ≡ distance e 0ˢ
  dist-D = trans (shift e x D) at-D

  -- D = m ⊕ x for the nearest symbol m = D ⊕ x of e.
  recover : ∀ {m} → D ⊕ˢ x ≡ m → D ≡ m ⊕ˢ x
  recover z = trans (sym (⊕-cancel D x)) (cong (_⊕ˢ x) z)

-- If c(0) is the only nearest codeword of e, every sent symbol is decoded correctly.
unique : ∀ {d r} (e : Block d r) (closest : ∀ m → distance e 0ˢ ≤ distance e m)
  (only : ∀ m → distance e m ≡ distance e 0ˢ → m ≡ 0ˢ) → ∀ x → decode (e ⊞ encode r x) ≡ x
unique e closest only x = trans (recover (only _ at-D)) (⊕-zeroˡ x)
  where open Nearest e closest x

-- Two-way ties.

module TwoWay {d r} (e : Block d r) (a : Symbol d) (a≢0 : a ≢ 0ˢ)
  (tie : distance e a ≡ distance e 0ˢ)
  (closest : ∀ m → distance e 0ˢ ≤ distance e m)
  (only : ∀ m → distance e m ≡ distance e 0ˢ → m ≡ 0ˢ ⊎ m ≡ a) where

  private
    module _ (x : Symbol d) where
      open Nearest e closest x public

      at-xa : distance y (x ⊕ˢ a) ≡ distance e 0ˢ
      at-xa = trans (shift e x (x ⊕ˢ a))
        (trans (cong (distance e) (trans (cong (_⊕ˢ x) (⊕-comm x a)) (⊕-cancel a x))) tie)

      xa≢x : x ⊕ˢ a ≢ x
      xa≢x eq = a≢0 (⊕-fixed x a eq)

      cases : D ≡ x ⊎ D ≡ x ⊕ˢ a
      cases with only (D ⊕ˢ x) at-D
      ... | inj₁ z = inj₁ (trans (recover z) (⊕-zeroˡ x))
      ... | inj₂ z = inj₂ (trans (recover z) (⊕-comm a x))

  -- Decoding x ⊕ e succeeds iff x comes before x ⊕ a.
  correct-iff : ∀ x → does (decode (e ⊞ encode r x) ≟ x) ≡ before x (x ⊕ˢ a)
  correct-iff x with cases x
  ... | inj₁ D≡x with decode (e ⊞ encode r x) ≟ x
  ...   | no ne = ⊥-elim (ne D≡x)
  ...   | yes _ with decode-least (e ⊞ encode r x) (x ⊕ˢ a) (trans (at-xa x) (sym (dist-D x)))
  ...     | inj₁ eq = ⊥-elim (xa≢x x (trans eq D≡x))
  ...     | inj₂ lt = sym (subst (λ z → before z (x ⊕ˢ a) ≡ true) D≡x lt)
  correct-iff x | inj₂ D≡xa with decode (e ⊞ encode r x) ≟ x
  ...   | yes D≡x = ⊥-elim (xa≢x x (trans (sym D≡xa) D≡x))
  ...   | no _ with decode-least (e ⊞ encode r x) x (trans (at-x x) (sym (dist-D x)))
  ...     | inj₁ eq = ⊥-elim (xa≢x x (sym (trans eq D≡xa)))
  ...     | inj₂ lt = sym (before-asym (x ⊕ˢ a) x (subst (λ z → before z x ≡ true) D≡xa lt))

  -- Exactly 2^d of the 2^(d+1) sent symbols are decoded correctly.
  two-way-tie : tally (λ x → does (decode (e ⊞ encode r x) ≟ x)) ≡ 2 ^ d
  two-way-tie = trans (tally-cong correct-iff) (half a a≢0)

-- A message-independent envelope for inner-decoder failure. If the
-- decoder returns a wrong symbol for some sent x, then some nonzero symbol
-- a is at least as close to the error block e as the zero codeword:
--   decode (e ⊞ c(x)) ≢ x  ⇒  ∃ a ≢ 0. distance e a ≤ distance e 0
-- (`envelope`). By linearity (`shift`) the event on the right does not
-- depend on x; it includes every tie. Its probability bounds the
-- worst-message failure probability of a block, whereas `TwoWay` gives
-- the exact random-message rate on two-way ties.
envelope : ∀ {d r} (e : Block d r) (x : Symbol d) → decode (e ⊞ encode r x) ≢ x →
  Σ (Symbol d) (λ a → a ≢ 0ˢ × distance e a ≤ distance e 0ˢ)
envelope {r = r} e x wrong = (D ⊕ˢ x) , nonzero , close
  where
  D = decode (e ⊞ encode r x)
  nonzero : D ⊕ˢ x ≢ 0ˢ
  nonzero z = wrong (trans (sym (⊕-cancel D x)) (trans (cong (_⊕ˢ x) z) (⊕-zeroˡ x)))
  close : distance e (D ⊕ˢ x) ≤ distance e 0ˢ
  close = subst₂ _≤_ (shift e x D) (trans (shift e x x) (cong (distance e) (⊕-self x))) (nearest (e ⊞ encode r x) x)
    where open import Relation.Binary.PropositionalEquality using (subst₂)
