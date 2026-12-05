{-# OPTIONS --safe --without-K #-}
-- Arbitrary ties of the Reed–Muller decoder.
--
-- `ReedMuller.decode` returns the least nearest symbol in the
-- lexicographic order `before` (slope bits first, then the constant bit;
-- false before true). Let e be an error block whose nearest symbols are
-- exactly 0 and the nonzero symbols of a list A. For the sent symbol x
-- the nearest symbols of e ⊕ c(x) are x and x ⊕ a (a ∈ A), so decoding
-- succeeds iff x comes before x ⊕ a for every a ∈ A (`correct-iff`).
--
-- x comes before x ⊕ a iff x has a 0 at the first nonzero position of a.
-- So success fixes one bit of x for each distinct leading position of the
-- elements of A. With `leads A` the number of distinct leading positions
-- (`leads`), exactly 2^(d+1) / 2^(leads A) symbols are decoded correctly
-- (`tie-count`): under a uniform sent symbol, decoding succeeds with
-- probability exactly 2^(−leads A). Two-way ties (A = [a]) give 1/2
-- (`TieFairness.two-way-tie`). Uniform tie-breaking would succeed with
-- probability 1/(|A| + 1) instead; the two agree only when leads A = 1 and
-- |A| = 1, i.e. for two-way ties. When A ∪ {0} is a linear subspace of
-- dimension j, its reduced echelon basis shows leads A = j, so success has
-- probability 2^(−j) = 1/|A ∪ {0}|, the uniform rate.
--
-- For a FIXED sent symbol x the decoder is not fair: x loses the two-way tie
-- against x ⊕ δ for exactly value(x) of the 2^(d+1) differences δ
-- (`loss-count`), where value(x) reads x as a binary number in the
-- decoder's order. With δ uniform over the nonzero differences, a tie is
-- lost with probability value(x)/(2^(d+1) − 1): 0 for the first symbol,
-- 1 for the last. This is the message dependence observed for HQC v5.1
-- (FindPeaks returns the smallest index) by Kirtchakov, "Certify" Part Q
-- (github.com/05oz/certify, hqc-dfr-paper, v0.21.1), as probability a/127
-- for a byte with low bits a when only the 7 slope bits are compared.
module HQC.Ties where

open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_; _xor_; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_)
import Data.Nat.Properties as N
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_)
open import Data.Bool.ListAction using (all)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Product.Base using (_,_; proj₁; proj₂; ∃; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import HQC.ReedMuller
open import HQC.MaximumLikelihood using (_≟_)
open import HQC.TieFairness using (_⊕ˢ_; 0ˢ; _⊞_; ⊕-comm; ⊕-cancel; ⊕-zeroˡ; ⊕-fixed; before-asym; tally; tally-cong; ind; module Nearest)

------------------------------------------------------------------------
-- Leading positions.

-- Elements of A with leading slope bit 0, with that bit removed.
rest : ∀ {d} → List (Symbol (suc d)) → List (Symbol d)
rest [] = []
rest ((false ∷ u , c) ∷ A) = (u , c) ∷ rest A
rest ((true ∷ u , c) ∷ A) = rest A

-- Some element of A has a 1 at the first position.
heads : ∀ {d} → List (Symbol (suc d)) → Bool
heads [] = false
heads ((k ∷ u , c) ∷ A) = k ∨ heads A

nonempty : ∀ {A : Set} → List A → Bool
nonempty [] = false
nonempty (_ ∷ _) = true

-- The number of distinct first nonzero positions of the elements of A.
leads : ∀ {d} → List (Symbol d) → ℕ
leads {zero} A = ind (nonempty A)
leads {suc d} A = ind (heads A) + leads (rest A)

-- x comes before x ⊕ a for every a ∈ A.
Wins : ∀ {d} → List (Symbol d) → Symbol d → Bool
Wins A x = all (λ a → before x (x ⊕ˢ a)) A

private
  nonzero-rest : ∀ {d} (A : List (Symbol (suc d))) → All (_≢ 0ˢ) A → All (_≢ 0ˢ) (rest A)
  nonzero-rest [] [] = []
  nonzero-rest ((false ∷ u , c) ∷ A) (ne ∷ nes) =
    (λ e → ne (cong (λ p → (false ∷ proj₁ p) , proj₂ p) e)) ∷ nonzero-rest A nes
  nonzero-rest ((true ∷ u , c) ∷ A) (_ ∷ nes) = nonzero-rest A nes

  rearrange : ∀ q H R → q ∧ (H ∧ R) ≡ H ∧ (q ∧ R)
  rearrange false false R = refl
  rearrange false true R = refl
  rearrange true H R = refl

  absorb : ∀ h H R → not h ∧ ((if H then not h else true) ∧ R) ≡ not h ∧ R
  absorb false false R = refl
  absorb false true R = refl
  absorb true H R = refl


-- Wins splits at the first position.
wins-split : ∀ {d} (A : List (Symbol (suc d))) h s b →
  Wins A (h ∷ s , b) ≡ (if heads A then not h else true) ∧ Wins (rest A) (s , b)
wins-split [] h s b = refl
wins-split ((false ∷ u , c) ∷ A) false s b =
  trans (cong (_ ∧_) (wins-split A false s b)) (rearrange (before (s , b) ((s , b) ⊕ˢ (u , c))) (if heads A then not false else true) (Wins (rest A) (s , b)))
wins-split ((false ∷ u , c) ∷ A) true s b =
  trans (cong (_ ∧_) (wins-split A true s b)) (rearrange (before (s , b) ((s , b) ⊕ˢ (u , c))) (if heads A then not true else true) (Wins (rest A) (s , b)))
wins-split ((true ∷ u , c) ∷ A) false s b = trans (wins-split A false s b) (same (heads A) _)
  where
  same : ∀ H R → (if H then true else true) ∧ R ≡ R
  same false R = refl
  same true R = refl
wins-split ((true ∷ u , c) ∷ A) true s b = refl

private
  -- Under a nonzero list, at d = 0 every element is ([] , true).
  wins-zero : ∀ (A : List (Symbol zero)) → All (_≢ 0ˢ) A → ∀ h →
    Wins A ([] , h) ≡ (if nonempty A then not h else true)
  wins-zero [] [] h = refl
  wins-zero (([] , false) ∷ A) (ne ∷ _) h = ⊥-elim (ne refl)
  wins-zero (([] , true) ∷ A) (_ ∷ nes) h = trans (cong (_ ∧_) (wins-zero A nes h)) (step (nonempty A) h)
    where
    step : ∀ P h → before {zero} ([] , h) ([] , h xor true) ∧ (if P then not h else true) ≡ not h
    step false false = refl
    step true false = refl
    step P true = refl

-- #{x : x wins against A} · 2^(leads A) = 2^(d+1).
wins-count : ∀ {d} (A : List (Symbol d)) → All (_≢ 0ˢ) A → tally (Wins A) * 2 ^ leads A ≡ 2 ^ suc d
wins-count {zero} A nes with nonempty A | wins-zero A nes
... | true | w = cong (_* 2) (cong₂ _+_ (cong ind (w false)) (cong ind (w true)))
... | false | w = cong (_* 1) (cong₂ _+_ (cong ind (w false)) (cong ind (w true)))
wins-count {suc d} A nes with heads A | wins-split A | wins-count (rest A) (nonzero-rest A nes)
... | true | w | IH = begin
  tally (Wins A) * 2 ^ (1 + leads (rest A))
    ≡⟨ cong (_* 2 ^ (1 + leads (rest A))) (cong₂ _+_ (tally-cong (λ p → w false (proj₁ p) (proj₂ p))) (tally-cong (λ p → w true (proj₁ p) (proj₂ p)))) ⟩
  (tally (Wins (rest A)) + tally {d} (λ _ → false)) * 2 ^ (1 + leads (rest A))
    ≡⟨ cong (λ z → (tally (Wins (rest A)) + z) * 2 ^ (1 + leads (rest A))) (HQC.TieFairness.tally-false d) ⟩
  (tally (Wins (rest A)) + 0) * (2 * 2 ^ leads (rest A))
    ≡⟨ shuffle (tally (Wins (rest A))) (2 ^ leads (rest A)) ⟩
  2 * (tally (Wins (rest A)) * 2 ^ leads (rest A))
    ≡⟨ cong (2 *_) IH ⟩
  2 ^ suc (suc d) ∎
  where
  open Relation.Binary.PropositionalEquality.≡-Reasoning
  import HQC.TieFairness
  shuffle : ∀ t p → (t + 0) * (2 * p) ≡ 2 * (t * p)
  shuffle = solve-∀
... | false | w | IH = begin
  tally (Wins A) * 2 ^ (0 + leads (rest A))
    ≡⟨ cong (_* 2 ^ leads (rest A)) (cong₂ _+_ (tally-cong (λ p → w false (proj₁ p) (proj₂ p))) (tally-cong (λ p → w true (proj₁ p) (proj₂ p)))) ⟩
  (tally (Wins (rest A)) + tally (Wins (rest A))) * 2 ^ leads (rest A)
    ≡⟨ shuffle (tally (Wins (rest A))) (2 ^ leads (rest A)) ⟩
  2 * (tally (Wins (rest A)) * 2 ^ leads (rest A))
    ≡⟨ cong (2 *_) IH ⟩
  2 ^ suc (suc d) ∎
  where
  open Relation.Binary.PropositionalEquality.≡-Reasoning
  shuffle : ∀ t p → (t + t) * p ≡ 2 * (t * p)
  shuffle = solve-∀

------------------------------------------------------------------------
-- The decoder on a tie between 0 and the symbols of A.

private
  all-intro : ∀ {d} {A : List (Symbol d)} {P : Symbol d → Bool} → (∀ {a} → a ∈ A → P a ≡ true) → all P A ≡ true
  all-intro {A = []} h = refl
  all-intro {A = a ∷ A} h rewrite h (here refl) = all-intro (λ m → h (there m))

  all-elim : ∀ {d} {A : List (Symbol d)} {P : Symbol d → Bool} → all P A ≡ true → ∀ {a} → a ∈ A → P a ≡ true
  all-elim {A = a ∷ A} {P} eq (here refl) with P a | eq
  ... | true | _ = refl
  all-elim {A = a ∷ A} {P} eq (there m) with P a | eq
  ... | true | eq′ = all-elim eq′ m

  ∈-nonzero : ∀ {d} {A : List (Symbol d)} → All (_≢ 0ˢ) A → ∀ {a} → a ∈ A → a ≢ 0ˢ
  ∈-nonzero (ne ∷ _) (here refl) = ne
  ∈-nonzero (_ ∷ nes) (there m) = ∈-nonzero nes m

  true≢false : true ≢ false
  true≢false ()

module Tie {d r} (e : Block d r) (A : List (Symbol d)) (nonzero : All (_≢ 0ˢ) A)
  (tie : ∀ {a} → a ∈ A → distance e a ≡ distance e 0ˢ)
  (closest : ∀ m → distance e 0ˢ ≤ distance e m)
  (only : ∀ m → distance e m ≡ distance e 0ˢ → m ≡ 0ˢ ⊎ m ∈ A) where

  private
    module _ (x : Symbol d) where
      open Nearest e closest x public

      at-xa : ∀ {a} → a ∈ A → distance y (x ⊕ˢ a) ≡ distance e 0ˢ
      at-xa {a} m = trans (shift e x (x ⊕ˢ a))
        (trans (cong (distance e) (trans (cong (_⊕ˢ x) (⊕-comm x a)) (⊕-cancel a x))) (tie m))
        where open import HQC.TieFairness using (shift)

      xa≢x : ∀ {a} → a ∈ A → x ⊕ˢ a ≢ x
      xa≢x m eq = ∈-nonzero nonzero m (⊕-fixed x _ eq)

      cases : D ≡ x ⊎ (∃ λ a → a ∈ A × D ≡ x ⊕ˢ a)
      cases with only (D ⊕ˢ x) at-D
      ... | inj₁ z = inj₁ (trans (recover z) (⊕-zeroˡ x))
      ... | inj₂ m = inj₂ (_ , m , trans (recover refl) (⊕-comm (D ⊕ˢ x) x))

  -- Decoding x ⊕ e succeeds iff x comes before x ⊕ a for every a ∈ A.
  correct-iff : ∀ x → does (decode (e ⊞ encode r x) ≟ x) ≡ Wins A x
  correct-iff x with cases x
  ... | inj₁ D≡x with decode (e ⊞ encode r x) ≟ x
  ...   | no ne = ⊥-elim (ne D≡x)
  ...   | yes _ = sym (all-intro λ {a} m → wins m)
    where
    wins : ∀ {a} → a ∈ A → before x (x ⊕ˢ a) ≡ true
    wins {a} m with decode-least (e ⊞ encode r x) (x ⊕ˢ a) (trans (at-xa x m) (sym (dist-D x)))
    ... | inj₁ eq = ⊥-elim (xa≢x x m (trans eq D≡x))
    ... | inj₂ lt = subst (λ z → before z (x ⊕ˢ a) ≡ true) D≡x lt
  correct-iff x | inj₂ (a , m , D≡xa) with decode (e ⊞ encode r x) ≟ x
  ...   | yes D≡x = ⊥-elim (xa≢x x m (trans (sym D≡xa) D≡x))
  ...   | no _ with decode-least (e ⊞ encode r x) x (trans (at-x x) (sym (dist-D x)))
  ...     | inj₁ eq = ⊥-elim (xa≢x x m (sym (trans eq D≡xa)))
  ...     | inj₂ lt with Wins A x in w
  ...       | false = refl
  ...       | true = ⊥-elim (true≢false (trans (sym (all-elim w m))
                (before-asym (x ⊕ˢ a) x (subst (λ z → before z x ≡ true) D≡xa lt))))

  -- #{x decoded correctly} · 2^(leads A) = 2^(d+1).
  tie-count : tally (λ x → does (decode (e ⊞ encode r x) ≟ x)) * 2 ^ leads A ≡ 2 ^ suc d
  tie-count = trans (cong (_* 2 ^ leads A) (tally-cong correct-iff)) (wins-count A nonzero)

------------------------------------------------------------------------
-- A fixed sent symbol.

-- The rank of x in the decoder's order: x read as a binary number, first
-- slope bit most significant, the constant bit least significant.
value : ∀ {d} → Symbol d → ℕ
value ([] , b) = ind b
value {suc d} (h ∷ s , b) = ind h * 2 ^ suc d + value (s , b)

-- x loses the tie against x ⊕ δ for exactly value(x) differences δ:
-- #{δ : x ⊕ δ comes before x} = value x.
loss-count : ∀ {d} (x : Symbol d) → tally (λ δ → before (x ⊕ˢ δ) x) ≡ value x
loss-count ([] , false) = refl
loss-count ([] , true) = refl
loss-count {suc d} (false ∷ s , b) =
  trans (cong₂ _+_ (loss-count (s , b)) (HQC.TieFairness.tally-false d)) (N.+-identityʳ _)
  where import HQC.TieFairness
loss-count {suc d} (true ∷ s , b) =
  trans (cong₂ _+_ (loss-count (s , b)) (HQC.TieFairness.tally-true d))
    (trans (N.+-comm (value (s , b)) _) (cong (_+ value (s , b)) (sym (N.*-identityˡ (2 ^ suc d)))))
  where import HQC.TieFairness
