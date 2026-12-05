{-# OPTIONS --safe --without-K #-}
-- The corrected Theorem 2 of ePrint 2026/461 for the actual duplicated
-- RM(1,7) code: upper bounds on the expected number of ML decoding
-- failures with uniform tie-breaking, for a uniform error of weight w.
--
-- Decoder model (`Coding.TieOutcomes`): the sent codeword 0 is compared
-- with each of the 255 nonzero codewords c by Hamming distance to the
-- received word e: c is closer, equally close or farther as
-- |e ⊕ c| <, =, > |e| (`compare`). An error is lost if some codeword is
-- closer, otherwise tied with the t equally close ones and decoded
-- correctly with probability 1/(t + 1).
--
-- For w < 64r (`Upper`), with h = 32r:
--   U = Σ_c #{e : c closer}       = 254·N₁,  N₁ = #{e : |e ∧ c| > h}  (`U-value`),
--   K = Σ_c #{e : c equally close} = 254·M₁,  M₁ = #{e : |e ∧ c| = h}  (`K-value`),
-- with N₁ and M₁ the binomial sums of `HQC.ReedMullerFailure.pair-sum`
-- (the all-ones codeword is never closer or tied, since |e| < 64r).
-- `Coding.TieOutcomes.Certified` then gives
--   2·(C − S) ≤ 2U + K                                         (`halves`),
--   z²·(z + K) ≤ (z + K)²·S,  z = C − U,  when U ≤ C              (`guarded`),
-- with C = C(128r, w) (`size≡`) and S the expected number of correct
-- decodings: the corrected Eq. (10), with the guard 254·N₁ ≤ C.
module HQC.ReedMullerUpper where

open import Data.Bool.Base using (Bool; true; false; not; _xor_; _∧_; if_then_else_; T)
import Data.Nat.Base
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; _≤ᵇ_; _<ᵇ_; _≡ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; replicate; lookup; fromList)
open import Data.List.Base using (List; []; _∷_; _++_; map; length; filterᵇ)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; _-_ to _-ℚ_; _≤_ to _≤ℚ_)
open import HQC.ReedMuller using (Symbol)
open import HQC.ReedMullerVectors using (len; codeword; codeword-weight; non-constant-weight)
open import HQC.ReedMullerFailure using (pair-sum; pair-count; Competitor; competitors; symbol)
open import Probability.FixedWeight as FW using (Vector; weight; common; vectors; count; count-cong; fixed-weight-count; choose)
open import Probability.ListTotals using (total-filterᵇ; total-map; total-gated-constant)
import Coding.TieOutcomes as TO
open TO using (Comparison; closer; equal; farther; sumFin; is-closer; is-equal; closers; equals)
import Coding.TieBound as TB
open TB using (⟦_⟧)

-- The 255 nonzero symbols: the 254 non-constant ones and the all-ones word.
all-symbols : List (Symbol 7)
all-symbols = map symbol competitors ++ (replicate 7 false , true) ∷ []

-- Distance comparison: a = |e ⊕ c| against b = |e ⊕ 0| = |e|.
by-distance : ℕ → ℕ → Comparison
by-distance a b = if a <ᵇ b then closer else (if a ≡ᵇ b then equal else farther)

private
  [_] : Bool → ℕ
  [ b ] = if b then 1 else 0

  T-true : ∀ {b} → T b → b ≡ true
  T-true {true} _ = refl

  true-T : ∀ {b} → b ≡ true → T b
  true-T refl = tt

  -- Two Booleans with equivalent truth are equal.
  bool-ext : ∀ {p q : Bool} → (T p → T q) → (T q → T p) → p ≡ q
  bool-ext {false} {false} _ _ = refl
  bool-ext {false} {true} _ g = ⊥-elim (g tt)
  bool-ext {true} {false} f _ = ⊥-elim (f tt)
  bool-ext {true} {true} _ _ = refl

  <ᵇ-iff : ∀ {a b c d} → (a < b → c < d) → (c < d → a < b) → (a <ᵇ b) ≡ (c <ᵇ d)
  <ᵇ-iff {a} {b} {c} {d} f g = bool-ext (λ t → NP.<⇒<ᵇ (f (NP.<ᵇ⇒< a b t))) (λ t → NP.<⇒<ᵇ (g (NP.<ᵇ⇒< c d t)))

  ≡ᵇ-iff : ∀ {a b c d} → (a ≡ b → c ≡ d) → (c ≡ d → a ≡ b) → (a ≡ᵇ b) ≡ (c ≡ᵇ d)
  ≡ᵇ-iff {a} {b} {c} {d} f g = bool-ext (λ t → NP.≡⇒≡ᵇ c d (f (NP.≡ᵇ⇒≡ a b t))) (λ t → NP.≡⇒≡ᵇ a b (g (NP.≡ᵇ⇒≡ c d t)))

  -- From a + 2x = W + b: a < b ⇔ W < 2x and a = b ⇔ W = 2x.
  shift-< : ∀ a b W x → a + 2 * x ≡ W + b → (a <ᵇ b) ≡ (W <ᵇ 2 * x)
  shift-< a b W x e = <ᵇ-iff
    (λ a<b → NP.+-cancelʳ-< b W (2 * x) (subst (_< 2 * x + b) e (subst (a + 2 * x <_) (NP.+-comm b (2 * x)) (NP.+-monoˡ-< (2 * x) a<b))))
    (λ W<2x → NP.+-cancelʳ-< (2 * x) a b (subst (_< b + 2 * x) (sym e) (subst (W + b <_) (NP.+-comm (2 * x) b) (NP.+-monoˡ-< b W<2x))))

  shift-≡ : ∀ a b W x → a + 2 * x ≡ W + b → (a ≡ᵇ b) ≡ (W ≡ᵇ 2 * x)
  shift-≡ a b W x e = ≡ᵇ-iff
    (λ a≡b → NP.+-cancelʳ-≡ b W (2 * x) (trans (sym e) (trans (cong (_+ 2 * x) a≡b) (NP.+-comm b (2 * x)))))
    (λ W≡2x → NP.+-cancelʳ-≡ (2 * x) a b (trans e (trans (cong (_+ b) W≡2x) (NP.+-comm (2 * x) b))))

  common≤weight : ∀ {n} (A v : Vector n) → common A v ≤ weight v
  common≤weight {zero} A v = z≤n
  common≤weight {suc n} A v with A zero | v zero
  ... | true | true = s≤s (common≤weight (FW.tail A) (FW.tail v))
  ... | false | true = NP.m≤n⇒m≤1+n (common≤weight (FW.tail A) (FW.tail v))
  ... | true | false = common≤weight (FW.tail A) (FW.tail v)
  ... | false | false = common≤weight (FW.tail A) (FW.tail v)

  total≡ : ∀ {A : Set} (f : A → ℕ) xs → TO.total f xs ≡ FW.total f xs
  total≡ f [] = refl
  total≡ f (x ∷ xs) = cong (f x +_) (total≡ f xs)

  count≡ : ∀ {A : Set} (p : A → Bool) xs → count p xs ≡ FW.total (λ x → [ p x ]) xs
  count≡ p [] = refl
  count≡ p (x ∷ xs) = cong ([ p x ] +_) (count≡ p xs)

  -- Σ_{i < |L|} f(L[i]) = Σ_{m ∈ L} f(m).
  sum-lookup : ∀ {A : Set} (f : A → ℕ) (L : List A) → sumFin (λ i → f (lookup (fromList L) i)) ≡ FW.total f L
  sum-lookup f [] = refl
  sum-lookup f (x ∷ L) = cong (f x +_) (sum-lookup f L)

module Upper (r w : ℕ) (w<D : w < 64 * r) where

  n h D : ℕ
  n = len 7 r
  h = 32 * r
  D = 64 * r

  -- The C(n, w) errors of weight w.
  errors : List (Vector n)
  errors = filterᵇ (λ e → weight e ≡ᵇ w) (vectors n)

  compare : Vector n → Fin (length all-symbols) → Comparison
  compare e i = by-distance (weight (λ t → codeword r m t xor e t)) (weight e)
    where m = lookup (fromList all-symbols) i

  open TO.Certified compare errors public using (outcomes; size≡; U; K; halves; guarded)

  -- Single-codeword counts.
  N₁ M₁ : ℕ
  N₁ = pair-sum (λ a b → (h <ᵇ a) ∧ (h <ᵇ b)) D w D
  M₁ = pair-sum (λ a b → (a ≡ᵇ h) ∧ (b ≡ᵇ h)) D w D

  private
    ∧-idem : ∀ b → (b ∧ b) ≡ b
    ∧-idem true = refl
    ∧-idem false = refl

    self-common : ∀ (A : Vector n) → weight A ≡ D → common A A ≡ D
    self-common A e = trans (FW.weight-cong (λ t → ∧-idem (A t))) e

    len-2D : ∀ r → len 7 r ≡ 64 * r + 64 * r
    len-2D r = trans (pow 7 r) (eq r)
      where
      pow : ∀ d r → len d r ≡ Data.Nat.Base._^_ 2 d * r
      pow zero r = sym (NP.+-identityʳ r)
      pow (suc d) r = trans (cong₂ _+_ (pow d r) (pow d r)) (double (Data.Nat.Base._^_ 2 d) r)
        where
        double : ∀ a r → a * r + a * r ≡ (2 * a) * r
        double = solve-∀
      eq : ∀ r → 128 * r ≡ 64 * r + 64 * r
      eq = solve-∀

    -- The comparison through the overlap with c: |e ⊕ c| + 2|c ∧ e| = |c| + |e|.
    link : ∀ (m : Symbol 7) (e : Vector n) →
      weight (λ t → codeword r m t xor e t) + 2 * common (codeword r m) e ≡ weight (codeword r m) + weight e
    link m e = xor-weight′ (codeword r m) e
      where open import Probability.WordMoments renaming (xor-weight to xor-weight′)

    closer-iff : ∀ m e → is-closer (by-distance (weight (λ t → codeword r m t xor e t)) (weight e)) ≡ [ weight (codeword r m) <ᵇ 2 * common (codeword r m) e ]
    closer-iff m e = trans (pick (weight (λ t → codeword r m t xor e t) <ᵇ weight e) (weight (λ t → codeword r m t xor e t) ≡ᵇ weight e))
      (cong [_] (shift-< (weight (λ t → codeword r m t xor e t)) (weight e) (weight (codeword r m)) (common (codeword r m) e) (link m e)))
      where
      pick : ∀ p q → is-closer (if p then closer else (if q then equal else farther)) ≡ [ p ]
      pick true q = refl
      pick false true = refl
      pick false false = refl

    equal-iff : ∀ m e → is-equal (by-distance (weight (λ t → codeword r m t xor e t)) (weight e)) ≡ [ weight (codeword r m) ≡ᵇ 2 * common (codeword r m) e ]
    equal-iff m e = trans (pick (weight (λ t → codeword r m t xor e t)) (weight e))
      (cong [_] (shift-≡ (weight (λ t → codeword r m t xor e t)) (weight e) (weight (codeword r m)) (common (codeword r m) e) (link m e)))
      where
      pick : ∀ a b → is-equal (by-distance a b) ≡ [ a ≡ᵇ b ]
      pick a b with a <ᵇ b in lt | a ≡ᵇ b in eq
      ... | false | true = refl
      ... | false | false = refl
      ... | true | false = refl
      ... | true | true = ⊥-elim (NP.<-irrefl (NP.≡ᵇ⇒≡ a b (true-T eq)) (NP.<ᵇ⇒< a b (true-T lt)))

    -- Per codeword, totals over the errors as counts over all vectors.
    over-errors : ∀ (g : Vector n → ℕ) → TO.total g errors ≡ FW.total (λ e → if weight e ≡ᵇ w then g e else 0) (vectors n)
    over-errors g = trans (total≡ g errors) (total-filterᵇ (λ e → weight e ≡ᵇ w) g (vectors n))

    gate : ∀ (p : Vector n → Bool) → FW.total (λ e → if weight e ≡ᵇ w then [ p e ] else 0) (vectors n) ≡ count (λ e → (weight e ≡ᵇ w) ∧ p e) (vectors n)
    gate p = trans (FW.total-cong pt (vectors n)) (sym (count≡ _ (vectors n)))
      where
      pt : ∀ e → (if weight e ≡ᵇ w then [ p e ] else 0) ≡ [ (weight e ≡ᵇ w) ∧ p e ]
      pt e with weight e ≡ᵇ w
      ... | true = refl
      ... | false = refl

    -- (2a < 2x) = (a < x), (2a = 2x) = (x = a).
    halve-< : ∀ a x → (2 * a <ᵇ 2 * x) ≡ (a <ᵇ x)
    halve-< a x = <ᵇ-iff (NP.*-cancelˡ-< 2 a x) (NP.*-monoʳ-< 2)
    halve-≡ : ∀ a x → (2 * a ≡ᵇ 2 * x) ≡ (x ≡ᵇ a)
    halve-≡ a x = ≡ᵇ-iff (λ e → sym (NP.*-cancelˡ-≡ a x 2 e)) (λ e → cong (2 *_) (sym e))

    two-h : 2 * h ≡ D
    two-h = eq r
      where
      eq : ∀ r → 2 * (32 * r) ≡ 64 * r
      eq = solve-∀

    -- A non-constant codeword: N₁ errors with it closer, M₁ tied.
    closers-nc : ∀ (p : Competitor) → TO.total (λ e → is-closer (by-distance (weight (λ t → codeword r (symbol p) t xor e t)) (weight e))) errors ≡ N₁
    closers-nc p@((s , nz) , k) = trans (over-errors (λ e → is-closer (by-distance (weight (λ t → codeword r (symbol p) t xor e t)) (weight e)))) (trans (FW.total-cong (λ e → cong (λ t → if weight e ≡ᵇ w then t else 0) (closer-iff (symbol p) e)) (vectors n))
      (trans (gate (λ e → weight (codeword r (symbol p)) <ᵇ 2 * common (codeword r (symbol p)) e)) (trans (count-cong pt (vectors n))
        (pair-count (codeword r (symbol p)) (codeword r (symbol p)) D D wc wc (self-common _ wc) (len-2D r) NP.≤-refl w (λ a b → (h <ᵇ a) ∧ (h <ᵇ b))))))
      where
      wc : weight (codeword r (symbol p)) ≡ D
      wc = non-constant-weight r s k nz
      pt : ∀ e → ((weight e ≡ᵇ w) ∧ (weight (codeword r (symbol p)) <ᵇ 2 * common (codeword r (symbol p)) e))
               ≡ ((weight e ≡ᵇ w) ∧ ((h <ᵇ common (codeword r (symbol p)) e) ∧ (h <ᵇ common (codeword r (symbol p)) e)))
      pt e = cong ((weight e ≡ᵇ w) ∧_) (trans (cong (λ t → t <ᵇ 2 * x) (trans wc (sym two-h))) (trans (halve-< h x) (sym (∧-idem (h <ᵇ x)))))
        where x = common (codeword r (symbol p)) e

    ties-nc : ∀ (p : Competitor) → TO.total (λ e → is-equal (by-distance (weight (λ t → codeword r (symbol p) t xor e t)) (weight e))) errors ≡ M₁
    ties-nc p@((s , nz) , k) = trans (over-errors (λ e → is-equal (by-distance (weight (λ t → codeword r (symbol p) t xor e t)) (weight e)))) (trans (FW.total-cong (λ e → cong (λ t → if weight e ≡ᵇ w then t else 0) (equal-iff (symbol p) e)) (vectors n))
      (trans (gate (λ e → weight (codeword r (symbol p)) ≡ᵇ 2 * common (codeword r (symbol p)) e)) (trans (count-cong pt (vectors n))
        (pair-count (codeword r (symbol p)) (codeword r (symbol p)) D D wc wc (self-common _ wc) (len-2D r) NP.≤-refl w (λ a b → (a ≡ᵇ h) ∧ (b ≡ᵇ h))))))
      where
      wc : weight (codeword r (symbol p)) ≡ D
      wc = non-constant-weight r s k nz
      pt : ∀ e → ((weight e ≡ᵇ w) ∧ (weight (codeword r (symbol p)) ≡ᵇ 2 * common (codeword r (symbol p)) e))
               ≡ ((weight e ≡ᵇ w) ∧ ((common (codeword r (symbol p)) e ≡ᵇ h) ∧ (common (codeword r (symbol p)) e ≡ᵇ h)))
      pt e = cong ((weight e ≡ᵇ w) ∧_) (trans (cong (λ t → t ≡ᵇ 2 * x) (trans wc (sym two-h))) (trans (halve-≡ h x) (sym (∧-idem (x ≡ᵇ h)))))
        where x = common (codeword r (symbol p)) e

    -- The all-ones codeword (weight 128r) is never closer or tied: 2|c ∧ e| ≤ 2w < 128r.
    ones : Symbol 7
    ones = replicate 7 false , true

    ones-weight : weight (codeword r ones) ≡ D + D
    ones-weight = trans (codeword-weight 7 r ones) (eq r)
      where
      eq : ∀ r → r * 128 ≡ 64 * r + 64 * r
      eq = solve-∀

    small : ∀ e → weight e ≡ w → 2 * common (codeword r ones) e < D + D
    small e we = NP.≤-<-trans (NP.*-monoʳ-≤ 2 (subst (common (codeword r ones) e ≤_) we (common≤weight _ e)))
      (subst (2 * w <_) (eq r) (NP.*-monoʳ-< 2 w<D))
      where
      eq : ∀ r → 2 * (64 * r) ≡ 64 * r + 64 * r
      eq = solve-∀

    never : ∀ (f : Comparison → ℕ) → f farther ≡ 0 → TO.total (λ e → f (by-distance (weight (λ t → codeword r ones t xor e t)) (weight e))) errors ≡ 0
    never f f0 = trans (over-errors (λ e → f (by-distance (weight (λ t → codeword r ones t xor e t)) (weight e)))) (zero-total (vectors n))
      where
      far : ∀ e → weight e ≡ w → by-distance (weight (λ t → codeword r ones t xor e t)) (weight e) ≡ farther
      far e we = cong₂ (λ p q → if p then closer else (if q then equal else farther))
          (trans (shift-< a (weight e) W x (link ones e)) (trans (cong (_<ᵇ 2 * x) ones-weight) (not-< (NP.<⇒≤ (small e we)))))
          (trans (shift-≡ a (weight e) W x (link ones e)) (trans (cong (_≡ᵇ 2 * x) ones-weight) (not-≡ (small e we))))
        where
        a = weight (λ t → codeword r ones t xor e t)
        W = weight (codeword r ones)
        x = common (codeword r ones) e
        not-< : ∀ {m k} → k ≤ m → (m <ᵇ k) ≡ false
        not-< {m} {k} k≤m with m <ᵇ k in lt
        ... | false = refl
        ... | true = ⊥-elim (NP.<⇒≱ (NP.<ᵇ⇒< m k (true-T lt)) k≤m)
        not-≡ : ∀ {m k} → k < m → (m ≡ᵇ k) ≡ false
        not-≡ {m} {k} k<m with m ≡ᵇ k in eq
        ... | false = refl
        ... | true = ⊥-elim (NP.<-irrefl (sym (NP.≡ᵇ⇒≡ m k (true-T eq))) k<m)
      zero-total : ∀ es → FW.total (λ e → if weight e ≡ᵇ w then f (by-distance (weight (λ t → codeword r ones t xor e t)) (weight e)) else 0) es ≡ 0
      zero-total [] = refl
      zero-total (e ∷ es) with weight e ≡ᵇ w in we
      ... | false = zero-total es
      ... | true = trans (cong (_+ FW.total (λ e → if weight e ≡ᵇ w then f (by-distance (weight (λ t → codeword r ones t xor e t)) (weight e)) else 0) es)
                           (trans (cong f (far e (NP.≡ᵇ⇒≡ (weight e) w (true-T we)))) f0)) (zero-total es)

    competitor-count : length competitors ≡ 254
    competitor-count = refl

    over-symbols : ∀ (g : Symbol 7 → ℕ) → sumFin (λ i → g (lookup (fromList all-symbols) i)) ≡ FW.total (λ p → g (symbol p)) competitors + (g ones + 0)
    over-symbols g = trans (sum-lookup g all-symbols) (trans (total-++ g (map symbol competitors) (ones ∷ [])) (cong (_+ (g ones + 0)) (total-map g symbol competitors)))
      where open import Probability.ListTotals using (total-++)

    constant-total : ∀ {A : Set} (c : ℕ) (xs : List A) → FW.total (λ _ → c) xs ≡ length xs * c
    constant-total c [] = refl
    constant-total c (x ∷ xs) = cong (c +_) (constant-total c xs)

  -- U = 254·N₁ and K = 254·M₁.
  U-value : sumFin (closers compare errors) ≡ 254 * N₁
  U-value = trans (over-symbols (λ m → TO.total (λ e → is-closer (by-distance (weight (λ t → codeword r m t xor e t)) (weight e))) errors))
    (trans (cong₂ _+_ (trans (FW.total-cong closers-nc competitors) (trans (constant-total N₁ competitors) (cong (_* N₁) competitor-count)))
                      (cong (_+ 0) (never is-closer refl)))
      (NP.+-identityʳ _))

  K-value : sumFin (equals compare errors) ≡ 254 * M₁
  K-value = trans (over-symbols (λ m → TO.total (λ e → is-equal (by-distance (weight (λ t → codeword r m t xor e t)) (weight e))) errors))
    (trans (cong₂ _+_ (trans (FW.total-cong ties-nc competitors) (trans (constant-total M₁ competitors) (cong (_* M₁) competitor-count)))
                      (cong (_+ 0) (never is-equal refl)))
      (NP.+-identityʳ _))

  -- C = C(128r, w).
  error-count : length errors ≡ choose n w
  error-count = trans (length-filter (vectors n)) (fixed-weight-count n w)
    where
    length-filter : ∀ es → length (filterᵇ (λ e → weight e ≡ᵇ w) es) ≡ count (λ e → weight e ≡ᵇ w) es
    length-filter [] = refl
    length-filter (e ∷ es) with weight e ≡ᵇ w
    ... | true = cong suc (length-filter es)
    ... | false = length-filter es

  -- Expected failures with uniform tie-breaking: 2(C − S) ≤ 2·254·N₁ + 254·M₁.
  halves-rm : TB.two *ℚ TB.failures outcomes ≤ℚ TB.two *ℚ ⟦ 254 * N₁ ⟧ +ℚ ⟦ 254 * M₁ ⟧
  halves-rm = subst₂ (λ u k → TB.two *ℚ TB.failures outcomes ≤ℚ TB.two *ℚ ⟦ u ⟧ +ℚ ⟦ k ⟧) U-value K-value halves

  -- The corrected Eq. (10): with z = C − 254·N₁ ≥ 0 and K = 254·M₁,
  -- z²(z + K) ≤ (z + K)²·S.
  guarded-rm : 254 * N₁ ≤ choose n w →
    let z = ⟦ choose n w ⟧ -ℚ ⟦ 254 * N₁ ⟧ ; k = ⟦ 254 * M₁ ⟧ in
    z *ℚ z *ℚ (z +ℚ k) ≤ℚ (z +ℚ k) *ℚ (z +ℚ k) *ℚ TB.successes outcomes
  guarded-rm U≤C = subst₃ (λ c u k → let z = c -ℚ ⟦ u ⟧ in z *ℚ z *ℚ (z +ℚ ⟦ k ⟧) ≤ℚ (z +ℚ ⟦ k ⟧) *ℚ (z +ℚ ⟦ k ⟧) *ℚ TB.successes outcomes)
    (trans size≡ (cong ⟦_⟧ error-count)) U-value K-value
    (guarded (subst₂ _≤_ (sym U-value) (sym error-count) U≤C))
    where
    subst₃ : ∀ {A B D : Set} (P : A → B → D → Set) {a a′ b b′ d d′} → a ≡ a′ → b ≡ b′ → d ≡ d′ → P a b d → P a′ b′ d′
    subst₃ P refl refl refl p = p
