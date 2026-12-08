{-# OPTIONS --safe --without-K #-}
-- Exact uniform-shell sum of the Reed–Muller hybrid proxy.
module HQC.ReedMullerShellHistogram where

open import Data.Nat.Base using (ℕ; _≡ᵇ_; _≤ᵇ_)
open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using (map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Probability.FixedWeight using (Vector; weight; common; vectors; count; total; choose; count-map; total-cong)
open import HQC.ReedMullerVectors using (len; codeword)
open import HQC.ReedMullerFailure using (Competitor; competitors; symbol)
import HQC.ReedMullerShellMajorant as M
import HQC.ShellReferenceHistogram as H

rivals : ∀ r → Data.List.Base.List (Vector (len 7 r))
rivals r = map (λ c → codeword r (symbol c)) competitors

-- The vector-indexed executable proxy counts the same rival occurrences
-- as the list used in the shell histogram.
proxy-list : ∀ r h cutoff (e : Vector (len 7 r)) → M.proxy r h cutoff e ≡
  (if cutoff ≤ᵇ weight e then 1 else count (λ A → h ≤ᵇ common A e) (rivals r))
proxy-list r h cutoff e = cong (λ z → if cutoff ≤ᵇ weight e then 1 else z)
  (trans (H.count-indices (λ c → h ≤ᵇ common (codeword r (symbol c)) e) competitors)
    (sym (count-map (λ A → h ≤ᵇ common A e) (λ c → codeword r (symbol c)) competitors)))

-- This is a count over the complete weight shell. It does not assert that
-- actual cyclic noise is uniform conditional on its weight.
shell-total : ∀ r shell h cutoff →
  total (λ e → if weight e ≡ᵇ shell then M.proxy r h cutoff e else 0) (vectors (len 7 r)) ≡
  (if cutoff ≤ᵇ shell then choose (len 7 r) shell else total (λ A → H.histogram A shell h) (rivals r))
shell-total r shell h cutoff = trans (total-cong (λ e → cong (λ z → if weight e ≡ᵇ shell then z else 0)
  (proxy-list r h cutoff e)) (vectors (len 7 r))) (H.shell-total (rivals r) shell h cutoff)

open import Data.Nat.Base using (zero; suc; _*_; _∸_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Product.Base using (_,_)
open import Probability.FixedWeight using (zeros; upto; total-cong)
open import Probability.ListTotals using (total-map)
open import Probability.WordMoments using (zeros-∸)
open import HQC.ReedMullerVectors using (non-constant-weight)

-- Common shell histogram of a balanced word; the complement size is
-- expressed without assuming a particular repetition count.
balanced : ∀ r shell h → ℕ
balanced r shell h = upto (λ j → if h ≤ᵇ j then
  choose (64 * r) j * choose (len 7 r ∸ 64 * r) (shell ∸ j) else 0) shell

private
  hist-size : ∀ {n} (A : Vector n) d shell h → weight A ≡ d →
    H.histogram A shell h ≡ upto (λ j → if h ≤ᵇ j then choose d j * choose (n ∸ d) (shell ∸ j) else 0) shell
  hist-size A d shell h eq rewrite zeros-∸ A | eq = refl

  constant-total : ∀ {A : Set} (xs : List A) c → total (λ _ → c) xs ≡ length xs * c
  constant-total [] c = refl
  constant-total (a ∷ as) c = cong (c Data.Nat.Base.+_) (constant-total as c)

  balanced-total : ∀ r shell h → total (λ A → H.histogram A shell h) (rivals r) ≡ 254 * balanced r shell h
  balanced-total r shell h = trans (total-map (λ A → H.histogram A shell h) (λ c → codeword r (symbol c)) competitors)
    (trans (total-cong point competitors) (constant-total competitors (balanced r shell h)))
    where
    point : ∀ c → H.histogram (codeword r (symbol c)) shell h ≡ balanced r shell h
    point ((s , nonzero) , bit) = hist-size (codeword r (s , bit)) (64 * r) shell h (non-constant-weight r s bit nonzero)

-- Explicit 254-rival count before division by the shell size.
-- Every nonconstant affine rival has the same within-shell overlap count.
competitor-histogram : ∀ r shell h (p : Competitor) →
  H.histogram (codeword r (symbol p)) shell h ≡ balanced r shell h
competitor-histogram r shell h ((s , nz) , bit) =
  hist-size (codeword r (s , bit)) (64 * r) shell h (non-constant-weight r s bit nz)

shell-total-balanced : ∀ r shell h cutoff →
  total (λ e → if weight e ≡ᵇ shell then M.proxy r h cutoff e else 0) (vectors (len 7 r)) ≡
  (if cutoff ≤ᵇ shell then choose (len 7 r) shell else 254 * balanced r shell h)
shell-total-balanced r shell h cutoff = trans (shell-total r shell h cutoff)
  (cong (λ z → if cutoff ≤ᵇ shell then choose (len 7 r) shell else z) (balanced-total r shell h))

open import Data.Nat.Base using (_≤_; _⊓_)
import Data.Nat.Properties as N

private
  cap-choice : ∀ a b (high : Bool) → (if high then a ≤ b else b ≤ a) →
    (if high then a else b) ≡ (a ⊓ b)
  cap-choice a b true le = sym (N.m≤n⇒m⊓n≡m le)
  cap-choice a b false le = sym (N.m≥n⇒m⊓n≡n le)

-- A separately certified crossing condition identifies the proxy's exact
-- shell sum with the smaller of the shell size and the union count.
shell-total-cap : ∀ r shell h cutoff →
  (if cutoff ≤ᵇ shell then choose (len 7 r) shell ≤ 254 * balanced r shell h
   else 254 * balanced r shell h ≤ choose (len 7 r) shell) →
  total (λ e → if weight e ≡ᵇ shell then M.proxy r h cutoff e else 0) (vectors (len 7 r)) ≡
  (choose (len 7 r) shell ⊓ (254 * balanced r shell h))
shell-total-cap r shell h cutoff crossing = trans (shell-total-balanced r shell h cutoff)
  (cap-choice (choose (len 7 r) shell) (254 * balanced r shell h) (cutoff ≤ᵇ shell) crossing)
