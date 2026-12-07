{-# OPTIONS --safe --without-K #-}
-- Low-weight structure of ML decoding for RM(1,7) repeated r times.
--
-- A nonzero codeword c of weight 64r competes with 0 for the received
-- error e (is strictly closer or tied) iff 2|e ∧ c| ≥ 64r
-- (`HQC.ReedMullerUpper`). For |e| = w:
--   * `complements-exclusive`: complementary codewords c, c̄ satisfy
--     |e ∧ c| + |e ∧ c̄| = w, so both compete only if w ≥ 64r;
--   * `triple-meet`: three non-constant codewords with linearly independent
--     slopes meet in 16r coordinates, from the pointwise identity
--     4[a∧b∧c] + [a⊕b] + [a⊕c] + [b⊕c] = [a] + [b] + [c] + [a⊕b⊕c];
--   * `independent-exclusive`: they all compete only if w ≥ 40r, from
--     [e∧a] + [e∧b] + [e∧c] ≤ 2[e] + [a∧b∧c].
-- Hence for w < 40r the slopes of the competing codewords span a space of
-- dimension at most two and contain no complementary pair: at most three
-- codewords compete. `contribution-closer` and `contribution-ties` give
-- the exact failure probability of an error with k strictly closer and t
-- tied competitors (uniform tie-breaking, ePrint 2026/461, Eq. (21)), for
-- k + t ≤ 3, as the third-order inclusion–exclusion polynomial
--   k + t/2 − C(k,2) − kt/2 − C(t,2)/3 + C(k,3) + C(k,2)t/2 + kC(t,2)/3 + C(t,3)/4,
-- scaled by 12 to stay in ℕ.
module HQC.ReedMullerLowWeight where

open import Data.Bool.Base using (Bool; true; false; not; _xor_; _∧_; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_; _×_)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; lookup; zipWith; replicate)
import Data.Vec.Properties as VP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (¬_)
open import HQC.ReedMuller using (Symbol; encode; phase)
open import HQC.ReedMullerWeights using (_⊕_; any; weight-of)
open import HQC.ReedMullerVectors using (len; flatten; codeword; codeword-weight; non-constant-weight; overlap-codewords)
open import Probability.FixedWeight using (Vector; weight; common; weight-cong; choose)
open import Probability.JointInclusion using (sub; sub-common)
open import Probability.SubsetSelection using (sub-sound)
import Data.Bool.Properties as BP

private
  [_] : Bool → ℕ
  [ b ] = if b then 1 else 0

------------------------------------------------------------------------
-- Pointwise inequalities and identities sum to weights.

ΣV : ∀ {n} → (Fin n → ℕ) → ℕ
ΣV {zero} f = 0
ΣV {suc n} f = f zero + ΣV (λ i → f (suc i))

weight-Σ : ∀ {n} (v : Vector n) → weight v ≡ ΣV (λ i → [ v i ])
weight-Σ {zero} v = refl
weight-Σ {suc n} v = cong ([ v zero ] +_) (weight-Σ (λ i → v (suc i)))

Σ-+ : ∀ {n} (f g : Fin n → ℕ) → ΣV (λ i → f i + g i) ≡ ΣV f + ΣV g
Σ-+ {zero} f g = refl
Σ-+ {suc n} f g = trans (cong (f zero + g zero +_) (Σ-+ (λ i → f (suc i)) (λ i → g (suc i)))) (sw (f zero) (g zero) _ _)
  where
  sw : ∀ a b c d → a + b + (c + d) ≡ a + c + (b + d)
  sw = solve-∀

Σ-* : ∀ {n} k (f : Fin n → ℕ) → ΣV (λ i → k * f i) ≡ k * ΣV f
Σ-* {zero} k f = sym (NP.*-zeroʳ k)
Σ-* {suc n} k f = trans (cong (k * f zero +_) (Σ-* k (λ i → f (suc i)))) (sym (NP.*-distribˡ-+ k (f zero) _))

Σ-mono : ∀ {n} {f g : Fin n → ℕ} → (∀ i → f i ≤ g i) → ΣV f ≤ ΣV g
Σ-mono {zero} le = z≤n
Σ-mono {suc n} le = NP.+-mono-≤ (le zero) (Σ-mono (λ i → le (suc i)))

Σ-cong : ∀ {n} {f g : Fin n → ℕ} → (∀ i → f i ≡ g i) → ΣV f ≡ ΣV g
Σ-cong {zero} e = refl
Σ-cong {suc n} e = cong₂ _+_ (e zero) (Σ-cong (λ i → e (suc i)))

------------------------------------------------------------------------
-- Generic vector facts.

-- Pointwise complementary A, B split every e.
complement-split : ∀ {n} (A B e : Vector n) → (∀ i → A i xor B i ≡ true) → common A e + common B e ≡ weight e
complement-split A B e c = trans (cong₂ _+_ (weight-Σ (λ i → A i ∧ e i)) (weight-Σ (λ i → B i ∧ e i))) (trans (sym (Σ-+ (λ i → [ A i ∧ e i ]) (λ i → [ B i ∧ e i ]))) (trans (Σ-cong pt) (sym (weight-Σ e))))
  where
  pt : ∀ i → [ A i ∧ e i ] + [ B i ∧ e i ] ≡ [ e i ]
  pt i = go (A i) (B i) (e i) (c i)
    where
    go : ∀ a b x → a xor b ≡ true → [ a ∧ x ] + [ b ∧ x ] ≡ [ x ]
    go true false x _ = NP.+-identityʳ _
    go false true true _ = refl
    go false true false _ = refl
    go true true x ()
    go false false x ()

-- 4|a∧b∧c| + |a⊕b| + |a⊕c| + |b⊕c| = |a| + |b| + |c| + |a⊕b⊕c|.
triple-identity : ∀ {n} (a b c : Vector n) →
  4 * weight (λ i → a i ∧ b i ∧ c i) + weight (λ i → a i xor b i) + weight (λ i → a i xor c i) + weight (λ i → b i xor c i)
  ≡ weight a + weight b + weight c + weight (λ i → (a i xor b i) xor c i)
triple-identity a b c =
  trans (cong₄ (λ p q r s → 4 * p + q + r + s) (weight-Σ (λ i → a i ∧ b i ∧ c i)) (weight-Σ (λ i → a i xor b i)) (weight-Σ (λ i → a i xor c i)) (weight-Σ (λ i → b i xor c i)))
    (trans (sym (lhs-Σ (λ i → [ a i ∧ b i ∧ c i ]) (λ i → [ a i xor b i ]) (λ i → [ a i xor c i ]) (λ i → [ b i xor c i ])))
      (trans (Σ-cong (λ i → pt (a i) (b i) (c i)))
        (trans (lhs-Σ′ (λ i → [ a i ]) (λ i → [ b i ]) (λ i → [ c i ]) (λ i → [ (a i xor b i) xor c i ])) (sym (cong₄ (λ p q r s → p + q + r + s) (weight-Σ a) (weight-Σ b) (weight-Σ c) (weight-Σ (λ i → (a i xor b i) xor c i)))))))
  where
  cong₄ : ∀ {A : Set} (f : ℕ → ℕ → ℕ → ℕ → A) {p p′ q q′ r r′ s s′} → p ≡ p′ → q ≡ q′ → r ≡ r′ → s ≡ s′ → f p q r s ≡ f p′ q′ r′ s′
  cong₄ f refl refl refl refl = refl
  pt : ∀ x y z → 4 * [ x ∧ y ∧ z ] + [ x xor y ] + [ x xor z ] + [ y xor z ] ≡ [ x ] + [ y ] + [ z ] + [ (x xor y) xor z ]
  pt true true true = refl
  pt true true false = refl
  pt true false true = refl
  pt true false false = refl
  pt false true true = refl
  pt false true false = refl
  pt false false true = refl
  pt false false false = refl
  lhs-Σ : ∀ {n} (p q r s : Fin n → ℕ) → ΣV (λ i → 4 * p i + q i + r i + s i) ≡ 4 * ΣV p + ΣV q + ΣV r + ΣV s
  lhs-Σ p q r s = trans (Σ-+ _ s) (cong (_+ ΣV s) (trans (Σ-+ _ r) (cong (_+ ΣV r) (trans (Σ-+ _ q) (cong (_+ ΣV q) (Σ-* 4 p))))))
  lhs-Σ′ : ∀ {n} (p q r s : Fin n → ℕ) → ΣV (λ i → p i + q i + r i + s i) ≡ ΣV p + ΣV q + ΣV r + ΣV s
  lhs-Σ′ p q r s = trans (Σ-+ _ s) (cong (_+ ΣV s) (trans (Σ-+ _ r) (cong (_+ ΣV r) (Σ-+ p q))))

-- |e∧a| + |e∧b| + |e∧c| ≤ 2|e| + |a∧b∧c|.
three-overlaps : ∀ {n} (a b c e : Vector n) →
  common a e + common b e + common c e ≤ 2 * weight e + weight (λ i → a i ∧ b i ∧ c i)
three-overlaps {n} a b c e =
  subst₂′ (sum3 (λ i → a i ∧ e i) (λ i → b i ∧ e i) (λ i → c i ∧ e i)) (sum2 e (λ i → a i ∧ b i ∧ c i)) (Σ-mono (λ i → pt (a i) (b i) (c i) (e i)))
  where
  subst₂′ : ∀ {x x′ y y′} → x ≡ x′ → y ≡ y′ → x ≤ y → x′ ≤ y′
  subst₂′ refl refl le = le
  pt : ∀ x y z u → [ x ∧ u ] + [ y ∧ u ] + [ z ∧ u ] ≤ 2 * [ u ] + [ x ∧ y ∧ z ]
  pt true true true true = NP.≤-refl
  pt true true false true = s≤s (s≤s z≤n)
  pt true false true true = s≤s (s≤s z≤n)
  pt true false false true = s≤s z≤n
  pt false true true true = s≤s (s≤s z≤n)
  pt false true false true = s≤s z≤n
  pt false false true true = s≤s z≤n
  pt false false false true = z≤n
  pt true true true false = z≤n
  pt true true false false = z≤n
  pt true false true false = z≤n
  pt true false false false = z≤n
  pt false true true false = z≤n
  pt false true false false = z≤n
  pt false false true false = z≤n
  pt false false false false = z≤n
  sum3 : ∀ (p q r : Vector n) → ΣV (λ i → [ p i ] + [ q i ] + [ r i ]) ≡ weight p + weight q + weight r
  sum3 p q r = trans (Σ-+ (λ i → [ p i ] + [ q i ]) (λ i → [ r i ])) (trans (cong₂ _+_ (Σ-+ (λ i → [ p i ]) (λ i → [ q i ])) refl) (sym (cong₂ _+_ (cong₂ _+_ (weight-Σ p) (weight-Σ q)) (weight-Σ r))))
  sum2 : ∀ (u t : Vector n) → ΣV (λ i → 2 * [ u i ] + [ t i ]) ≡ 2 * weight u + weight t
  sum2 u t = trans (Σ-+ (λ i → 2 * [ u i ]) (λ i → [ t i ])) (sym (cong₂ _+_ (trans (cong (2 *_) (weight-Σ u)) (sym (Σ-* 2 (λ i → [ u i ])))) (weight-Σ t)))

------------------------------------------------------------------------
-- RM(1, 7): codewords are additive.

private
  phase-xor : ∀ h h′ c c′ → phase h c xor phase h′ c′ ≡ phase (h xor h′) (c xor c′)
  phase-xor false false c c′ = refl
  phase-xor false true c c′ = xor-not c c′
    where
    xor-not : ∀ a b → a xor not b ≡ not (a xor b)
    xor-not true true = refl
    xor-not true false = refl
    xor-not false true = refl
    xor-not false false = refl
  phase-xor true false c c′ = not-xor c c′
    where
    not-xor : ∀ a b → not a xor b ≡ not (a xor b)
    not-xor true true = refl
    not-xor true false = refl
    not-xor false true = refl
    not-xor false false = refl
  phase-xor true true c c′ = nn c c′
    where
    nn : ∀ a b → not a xor not b ≡ a xor b
    nn true true = refl
    nn true false = refl
    nn false true = refl
    nn false false = refl

flatten-xor : ∀ d r (m m′ : Symbol d) → flatten (encode r (m ⊕ m′)) ≡ zipWith _xor_ (flatten (encode r m)) (flatten (encode r m′))
flatten-xor zero r ([] , c) ([] , c′) = sym (VP.zipWith-replicate _xor_ c c′)
flatten-xor (suc d) r (h ∷ s , c) (h′ ∷ s′ , c′) =
  trans (cong₂ _++_ (flatten-xor d r (s , c) (s′ , c′))
                    (trans (cong (λ b → flatten (encode r (zipWith _xor_ s s′ , b))) (sym (phase-xor h h′ c c′)))
                           (flatten-xor d r (s , phase h c) (s′ , phase h′ c′))))
    (sym (VP.zipWith-++ _xor_ (flatten (encode r (s , c))) (flatten (encode r (s , phase h c))) (flatten (encode r (s′ , c′))) (flatten (encode r (s′ , phase h′ c′)))))

codeword-xor : ∀ {d} r (m m′ : Symbol d) t → codeword r (m ⊕ m′) t ≡ codeword r m t xor codeword r m′ t
codeword-xor {d} r m m′ t = trans (cong (λ u → lookup u t) (flatten-xor d r m m′)) (VP.lookup-zipWith _xor_ t (flatten (encode r m)) (flatten (encode r m′)))

-- Two codewords with the same slope and different constants are complementary.
complementary : ∀ r (s : Vec Bool 7) c t → codeword r (s , c) t xor codeword r (s , not c) t ≡ true
complementary r s c t = trans (sym (codeword-xor r (s , c) (s , not c) t)) (trans (cong (λ m → codeword r m t) (cong₂ _,_ (self s) (xn c))) (ones 7 t))
  where
  self : ∀ {d} (v : Vec Bool d) → zipWith _xor_ v v ≡ replicate d false
  self [] = refl
  self (true ∷ v) = cong (false ∷_) (self v)
  self (false ∷ v) = cong (false ∷_) (self v)
  xn : ∀ b → b xor not b ≡ true
  xn true = refl
  xn false = refl
  ones : ∀ d (t : Fin (len d r)) → codeword r (replicate d false , true) t ≡ true
  ones d t = trans (cong (λ u → lookup u t) (all-true d)) (VP.lookup-replicate t true)
    where
    all-true : ∀ d → flatten (encode r (replicate d false , true)) ≡ replicate (len d r) true
    all-true zero = refl
    all-true (suc d) = trans (cong₂ _++_ (all-true d) (all-true d)) (rep (len d r) (len d r))
      where
      rep : ∀ m n → replicate m true ++ replicate n true ≡ replicate (m + n) true
      rep zero n = refl
      rep (suc m) n = cong (true ∷_) (rep m n)

-- The complement of the sum of two affine words contains their
-- intersection.
affine-third-support : ∀ r (s t : Vec Bool 7) c d i →
  codeword r (s , c) i ≡ true → codeword r (t , d) i ≡ true →
  codeword r (zipWith _xor_ s t , not (c xor d)) i ≡ true
affine-third-support r s t c d i a b =
  subst (λ x → x xor codeword r (zipWith _xor_ s t , not (c xor d)) i ≡ true)
    zero-xor (complementary r (zipWith _xor_ s t) (c xor d) i)
  where
  zero-xor : codeword r (zipWith _xor_ s t , c xor d) i ≡ false
  zero-xor = trans (codeword-xor r (s , c) (t , d) i) (trans (cong₂ _xor_ a b) refl)

------------------------------------------------------------------------
-- Competition: 2|e ∧ c| ≥ 64r.

Competes : ∀ r → Vector (len 7 r) → Vector (len 7 r) → Set
Competes r c e = 64 * r ≤ 2 * common c e

-- At half the nonconstant codeword weight, competition requires that
-- every error position belongs to the codeword support.
boundary-overlap : ∀ r (c e : Vector (len 7 r)) → weight e ≡ 32 * r →
  Competes r c e → common c e ≡ weight e
boundary-overlap r c e we competes = NP.≤-antisym upper lower
  where
  upper : common c e ≤ weight e
  upper = subst₂ _≤_ (sym (weight-Σ (λ i → c i ∧ e i))) (sym (weight-Σ e))
    (Σ-mono (λ i → pt (c i) (e i)))
    where
    pt : ∀ a b → [ a ∧ b ] ≤ [ b ]
    pt false false = z≤n
    pt false true = z≤n
    pt true false = z≤n
    pt true true = NP.≤-refl
  twice : ∀ r → 64 * r ≡ 2 * (32 * r)
  twice = solve-∀
  lower : weight e ≤ common c e
  lower = NP.*-cancelˡ-≤ 2
    (subst (λ z → z ≤ 2 * common c e) (sym (trans (cong (2 *_) we) (sym (twice r)))) competes)

boundary-contained : ∀ r (c e : Vector (len 7 r)) → weight e ≡ 32 * r →
  Competes r c e → sub e c ≡ true
boundary-contained r c e we competes = trans (sym (sub-common e c)) (is-true overlap-eq)
  where
  overlap-eq : common e c ≡ weight e
  overlap-eq = trans (weight-cong (λ i → BP.∧-comm (e i) (c i))) (boundary-overlap r c e we competes)
  is-true : ∀ {a b} → a ≡ b → (a Data.Nat.Base.≡ᵇ b) ≡ true
  is-true {a} {b} eq = convert (NP.≡⇒≡ᵇ a b eq)
    where
    open import Data.Bool.Base using (T)
    convert : ∀ {x} → T x → x ≡ true
    convert {true} _ = refl
    convert {false} ()

boundary-no-strict : ∀ r (c e : Vector (len 7 r)) → weight e ≡ 32 * r →
  ¬ (64 * r < 2 * common c e)
boundary-no-strict r c e we strict = NP.<-irrefl (sym eq) strict
  where
  twice : ∀ r → 2 * (32 * r) ≡ 64 * r
  twice = solve-∀
  eq : 2 * common c e ≡ 64 * r
  eq = trans (cong (2 *_) (boundary-overlap r c e we (NP.<⇒≤ strict)))
    (trans (cong (2 *_) we) (twice r))

private
  open import Data.Empty using (⊥-elim)
  open import Probability.FixedWeight using (tail)

  support-weight-mono : ∀ {n} (a b : Vector n) →
    (∀ i → a i ≡ true → b i ≡ true) → weight a ≤ weight b
  support-weight-mono a b included = subst₂ _≤_ (sym (weight-Σ a)) (sym (weight-Σ b))
    (Σ-mono (λ i → pt (a i) (b i) (included i)))
    where
    pt : ∀ x y → (x ≡ true → y ≡ true) → [ x ] ≤ [ y ]
    pt false y _ = z≤n
    pt true true _ = NP.≤-refl
    pt true false f with () ← f refl

  support-equal : ∀ {n} (a b : Vector n) →
    (∀ i → a i ≡ true → b i ≡ true) → weight a ≡ weight b → ∀ i → a i ≡ b i
  support-equal {zero} a b included eq ()
  support-equal {suc n} a b included eq i with a zero in az | b zero in bz
  ... | true | false = ⊥-elim (bad (trans (sym bz) (included zero az)))
    where
    bad : false ≡ true → Data.Empty.⊥
    bad ()
  ... | false | true = ⊥-elim (NP.<-irrefl eq (s≤s tail≤))
    where
    tail≤ : weight (tail a) ≤ weight (tail b)
    tail≤ = support-weight-mono (tail a) (tail b) (λ j → included (suc j))
  ... | false | false with i
  ...   | zero = trans az (sym bz)
  ...   | suc j = support-equal (tail a) (tail b) (λ t → included (suc t)) eq j
  support-equal {suc n} a b included eq i | true | true with i
  ...   | zero = trans az (sym bz)
  ...   | suc j = support-equal (tail a) (tail b) (λ t → included (suc t)) (NP.suc-injective eq) j

-- A common subset with the same weight as the intersection is the
-- intersection, pointwise.
support-intersection : ∀ {n} (a b e : Vector n) → sub e a ≡ true → sub e b ≡ true →
  weight e ≡ weight (λ i → a i ∧ b i) → ∀ i → e i ≡ (a i ∧ b i)
support-intersection {n} a b e ea eb same =
  support-equal {n = n} e (λ i → a i ∧ b i) included same
  where
  sa : ∀ i → e i ≡ true → a i ≡ true
  sa = sub-sound {n = n} e a ea
  sb : ∀ i → e i ≡ true → b i ≡ true
  sb = sub-sound {n = n} e b eb
  included : ∀ i → e i ≡ true → (a i ∧ b i) ≡ true
  included i selected rewrite sa i selected | sb i selected = refl

boundary-pair-intersection : ∀ r (a b e : Vector (len 7 r)) →
  weight e ≡ 32 * r → Competes r a e → Competes r b e →
  weight (λ i → a i ∧ b i) ≡ 32 * r →
  ∀ i → e i ≡ (a i ∧ b i)
boundary-pair-intersection r a b e we ca cb wi =
  support-intersection a b e (boundary-contained r a e we ca)
    (boundary-contained r b e we cb) (trans we (sym wi))

boundary-nonparallel-pair : ∀ r (s t : Vec Bool 7) c d (e : Vector (len 7 r)) →
  any s ≡ true → any t ≡ true → any (zipWith _xor_ s t) ≡ true →
  weight e ≡ 32 * r → Competes r (codeword r (s , c)) e →
  Competes r (codeword r (t , d)) e →
  ∀ i → e i ≡ (codeword r (s , c) i ∧ codeword r (t , d) i)
boundary-nonparallel-pair r s t c d e sn tn distinct we ca cb =
  boundary-pair-intersection r (codeword r (s , c)) (codeword r (t , d)) e we ca cb
    (trans (overlap-codewords r s c t d sn tn)
      (cong (λ x → if x then 32 * r else (if c xor d then 0 else 64 * r)) distinct))

boundary-third-competes : ∀ r (s t : Vec Bool 7) c d (e : Vector (len 7 r)) →
  any s ≡ true → any t ≡ true → any (zipWith _xor_ s t) ≡ true →
  weight e ≡ 32 * r → Competes r (codeword r (s , c)) e →
  Competes r (codeword r (t , d)) e →
  Competes r (codeword r (zipWith _xor_ s t , not (c xor d))) e
boundary-third-competes r s t c d e sn tn distinct we ca cb =
  subst (λ z → 64 * r ≤ 2 * z) (sym full) bound
  where
  a = codeword r (s , c)
  b = codeword r (t , d)
  third = codeword r (zipWith _xor_ s t , not (c xor d))
  pair = boundary-nonparallel-pair r s t c d e sn tn distinct we ca cb
  present : ∀ i → e i ≡ true → third i ≡ true
  present i selected = affine-third-support r s t c d i
    (BP.∧-conicalˡ (a i) (b i) (trans (sym (pair i)) selected))
    (BP.∧-conicalʳ (a i) (b i) (trans (sym (pair i)) selected))
  pt : ∀ i → (third i ∧ e i) ≡ e i
  pt i with e i in ei
  ... | false = BP.∧-zeroʳ (third i)
  ... | true = trans (cong (_∧ true) (present i ei)) refl
  full : common third e ≡ weight e
  full = weight-cong pt
  twice : ∀ r → 64 * r ≡ 2 * (32 * r)
  twice = solve-∀
  bound : 64 * r ≤ 2 * weight e
  bound = NP.≤-reflexive (trans (twice r) (sym (cong (2 *_) we)))

complements-exclusive : ∀ r w (s : Vec Bool 7) c (e : Vector (len 7 r)) → weight e ≡ w → w < 64 * r →
  ¬ (Competes r (codeword r (s , c)) e × Competes r (codeword r (s , not c)) e)
complements-exclusive r w s c e we w< (p , q) = NP.<-irrefl refl (NP.<-≤-trans lt (NP.+-mono-≤ p q))
  where
  split = complement-split (codeword r (s , c)) (codeword r (s , not c)) e (complementary r s c)
  lt : 2 * common (codeword r (s , c)) e + 2 * common (codeword r (s , not c)) e < 64 * r + 64 * r
  lt = subst (_< 64 * r + 64 * r) (sym (trans (sym (NP.*-distribˡ-+ 2 (common (codeword r (s , c)) e) (common (codeword r (s , not c)) e))) (cong (2 *_) (trans split we))))
         (subst (2 * w <_) (two r) (NP.*-monoʳ-< 2 w<))
    where
    two : ∀ r → 2 * (64 * r) ≡ 64 * r + 64 * r
    two = solve-∀

-- Non-constant symbols with linearly independent slopes.
record Independent (s₁ s₂ s₃ : Vec Bool 7) : Set where
  field
    one₁ : any s₁ ≡ true
    one₂ : any s₂ ≡ true
    one₃ : any s₃ ≡ true
    one₁₂ : any (zipWith _xor_ s₁ s₂) ≡ true
    one₁₃ : any (zipWith _xor_ s₁ s₃) ≡ true
    one₂₃ : any (zipWith _xor_ s₂ s₃) ≡ true
    one₁₂₃ : any (zipWith _xor_ (zipWith _xor_ s₁ s₂) s₃) ≡ true

module _ (r : ℕ) {s₁ s₂ s₃ : Vec Bool 7} (c₁ c₂ c₃ : Bool) (I : Independent s₁ s₂ s₃) where
  open Independent I
  private
    a b c : Vector (len 7 r)
    a = codeword r (s₁ , c₁)
    b = codeword r (s₂ , c₂)
    c = codeword r (s₃ , c₃)

    pair : ∀ (m m′ : Symbol 7) → any (Data.Product.Base.proj₁ (m ⊕ m′)) ≡ true →
      weight (λ t → codeword r m t xor codeword r m′ t) ≡ 64 * r
    pair m m′ h = trans (weight-cong (λ t → sym (codeword-xor r m m′ t))) (non-constant-weight r (Data.Product.Base.proj₁ (m ⊕ m′)) (Data.Product.Base.proj₂ (m ⊕ m′)) h)

    all-three : weight (λ t → (a t xor b t) xor c t) ≡ 64 * r
    all-three = trans (weight-cong (λ t → trans (cong (_xor c t) (sym (codeword-xor r (s₁ , c₁) (s₂ , c₂) t)))
                                         (sym (codeword-xor r ((s₁ , c₁) ⊕ (s₂ , c₂)) (s₃ , c₃) t))))
                      (non-constant-weight r (zipWith _xor_ (zipWith _xor_ s₁ s₂) s₃) ((c₁ xor c₂) xor c₃) one₁₂₃)

  -- |a ∧ b ∧ c| = 16r.
  triple-meet : weight (λ t → a t ∧ b t ∧ c t) ≡ 16 * r
  triple-meet = NP.*-cancelˡ-≡ _ (16 * r) 4 (NP.+-cancelʳ-≡ (64 * r + 64 * r + 64 * r) _ _ (trans eq (key r)))
    where
    eq : 4 * weight (λ t → a t ∧ b t ∧ c t) + (64 * r + 64 * r + 64 * r) ≡ 64 * r + 64 * r + 64 * r + 64 * r
    eq = trans (re (4 * weight (λ t → a t ∧ b t ∧ c t)) (64 * r)) (trans (sym (trans (sym (triple-identity a b c))
           (cong₂ _+_ (cong₂ _+_ (cong (4 * weight (λ t → a t ∧ b t ∧ c t) +_) (pair (s₁ , c₁) (s₂ , c₂) one₁₂)) (pair (s₁ , c₁) (s₃ , c₃) one₁₃)) (pair (s₂ , c₂) (s₃ , c₃) one₂₃))))
           (cong₂ _+_ (cong₂ _+_ (cong₂ _+_ (non-constant-weight r s₁ c₁ one₁) (non-constant-weight r s₂ c₂ one₂)) (non-constant-weight r s₃ c₃ one₃)) all-three))
      where
      re : ∀ x y → x + (y + y + y) ≡ x + y + y + y
      re = solve-∀
    key : ∀ r → 64 * r + 64 * r + 64 * r + 64 * r ≡ 4 * (16 * r) + (64 * r + 64 * r + 64 * r)
    key = solve-∀

  -- Three codewords with independent slopes compete together only if w ≥ 40r.
  independent-exclusive : ∀ w (e : Vector (len 7 r)) → weight e ≡ w → w < 40 * r →
    ¬ (Competes r a e × Competes r b e × Competes r c e)
  independent-exclusive w e we w< (p , q , u) = NP.<-irrefl refl (NP.<-≤-trans upper lower)
    where
    lower : 64 * r + 64 * r + 64 * r ≤ 2 * (common a e + common b e + common c e)
    lower = subst (64 * r + 64 * r + 64 * r ≤_) (sym (d3 (common a e) (common b e) (common c e))) (NP.+-mono-≤ (NP.+-mono-≤ p q) u)
      where
      d3 : ∀ x y z → 2 * (x + y + z) ≡ 2 * x + 2 * y + 2 * z
      d3 = solve-∀
    upper : 2 * (common a e + common b e + common c e) < 64 * r + 64 * r + 64 * r
    upper = NP.≤-<-trans (NP.*-monoʳ-≤ 2 (subst (λ x → common a e + common b e + common c e ≤ 2 * weight e + x) triple-meet (three-overlaps a b c e)))
              (subst₂ _<_ (trans (l w r) (cong (λ x → 2 * (2 * x + 16 * r)) (sym we))) (fin r)
                (NP.+-monoˡ-< (32 * r) (NP.*-monoʳ-< 4 w<)))
      where
      open Relation.Binary.PropositionalEquality using (subst₂)
      l : ∀ w r → 4 * w + 32 * r ≡ 2 * (2 * w + 16 * r)
      l = solve-∀
      fin : ∀ r → 4 * (40 * r) + 32 * r ≡ 64 * r + 64 * r + 64 * r
      fin = solve-∀

-- Three distinct competing nonzero slopes at the boundary are dependent.
boundary-dependent-third : ∀ r (s t u : Vec Bool 7) c d f (e : Vector (len 7 (suc r))) →
  any s ≡ true → any t ≡ true → any u ≡ true →
  any (zipWith _xor_ s t) ≡ true → any (zipWith _xor_ s u) ≡ true →
  any (zipWith _xor_ t u) ≡ true → weight e ≡ 32 * suc r →
  Competes (suc r) (codeword (suc r) (s , c)) e →
  Competes (suc r) (codeword (suc r) (t , d)) e →
  Competes (suc r) (codeword (suc r) (u , f)) e →
  any (zipWith _xor_ (zipWith _xor_ s t) u) ≡ false
boundary-dependent-third r s t u c d f e sn tn un st su tu we ca cb cc
  with any (zipWith _xor_ (zipWith _xor_ s t) u) in stu
... | false = refl
... | true = Data.Empty.⊥-elim (independent-exclusive (suc r) {s₁ = s} {s₂ = t} {s₃ = u} c d f
  (record { one₁ = sn ; one₂ = tn ; one₃ = un ; one₁₂ = st ; one₁₃ = su ; one₂₃ = tu ; one₁₂₃ = stu })
  (32 * suc r) e we (NP.*-monoˡ-< (suc r) (D.from-yes (32 NP.<? 40))) (ca , cb , cc))
  where
  import Data.Empty
  import Relation.Nullary.Decidable as D

private
  xor-zero-equal : ∀ {n} (a b : Vec Bool n) → any (zipWith _xor_ a b) ≡ false → a ≡ b
  xor-zero-equal [] [] eq = refl
  xor-zero-equal (false ∷ a) (false ∷ b) eq = cong (false ∷_) (xor-zero-equal a b eq)
  xor-zero-equal (true ∷ a) (true ∷ b) eq = cong (true ∷_) (xor-zero-equal a b eq)
  xor-zero-equal (false ∷ a) (true ∷ b) ()
  xor-zero-equal (true ∷ a) (false ∷ b) ()

boundary-third-slope : ∀ r (s t u : Vec Bool 7) c d f (e : Vector (len 7 (suc r))) →
  any s ≡ true → any t ≡ true → any u ≡ true →
  any (zipWith _xor_ s t) ≡ true → any (zipWith _xor_ s u) ≡ true →
  any (zipWith _xor_ t u) ≡ true → weight e ≡ 32 * suc r →
  Competes (suc r) (codeword (suc r) (s , c)) e →
  Competes (suc r) (codeword (suc r) (t , d)) e →
  Competes (suc r) (codeword (suc r) (u , f)) e →
  u ≡ zipWith _xor_ s t
boundary-third-slope r s t u c d f e sn tn un st su tu we ca cb cc =
  sym (xor-zero-equal (zipWith _xor_ s t) u
    (boundary-dependent-third r s t u c d f e sn tn un st su tu we ca cb cc))

boundary-unique-phase : ∀ r (s : Vec Bool 7) c d (e : Vector (len 7 (suc r))) →
  weight e ≡ 32 * suc r → Competes (suc r) (codeword (suc r) (s , c)) e →
  Competes (suc r) (codeword (suc r) (s , d)) e → c ≡ d
boundary-unique-phase r s false false e we ca cb = refl
boundary-unique-phase r s true true e we ca cb = refl
boundary-unique-phase r s false true e we ca cb =
  Data.Empty.⊥-elim (complements-exclusive (suc r) (32 * suc r) s false e we below (ca , cb))
  where
  import Data.Empty
  import Relation.Nullary.Decidable as D
  below : 32 * suc r < 64 * suc r
  below = NP.*-monoˡ-< (suc r) (D.from-yes (32 NP.<? 64))
boundary-unique-phase r s true false e we ca cb =
  Data.Empty.⊥-elim (complements-exclusive (suc r) (32 * suc r) s true e we below (ca , cb))
  where
  import Data.Empty
  import Relation.Nullary.Decidable as D
  below : 32 * suc r < 64 * suc r
  below = NP.*-monoˡ-< (suc r) (D.from-yes (32 NP.<? 64))

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

boundary-competitor-classification : ∀ r (s t u : Vec Bool 7) c d f (e : Vector (len 7 (suc r))) →
  any s ≡ true → any t ≡ true → any u ≡ true → any (zipWith _xor_ s t) ≡ true →
  weight e ≡ 32 * suc r → Competes (suc r) (codeword (suc r) (s , c)) e →
  Competes (suc r) (codeword (suc r) (t , d)) e →
  Competes (suc r) (codeword (suc r) (u , f)) e →
  (u ≡ s × f ≡ c) ⊎ (u ≡ t × f ≡ d) ⊎
  (u ≡ zipWith _xor_ s t × f ≡ not (c xor d))
boundary-competitor-classification r s t u c d f e sn tn un st we ca cb cu
  with any (zipWith _xor_ s u) in su
... | false = inj₁ (us , same-phase)
  where
  us : u ≡ s
  us = sym (xor-zero-equal s u su)
  same-phase : f ≡ c
  same-phase = boundary-unique-phase r s f c e we
    (subst (λ z → Competes (suc r) (codeword (suc r) (z , f)) e) us cu) ca
... | true with any (zipWith _xor_ t u) in tu
...   | false = inj₂ (inj₁ (ut , same-phase))
  where
  ut : u ≡ t
  ut = sym (xor-zero-equal t u tu)
  same-phase : f ≡ d
  same-phase = boundary-unique-phase r t f d e we
    (subst (λ z → Competes (suc r) (codeword (suc r) (z , f)) e) ut cu) cb
...   | true = inj₂ (inj₂ (third , same-phase))
  where
  third : u ≡ zipWith _xor_ s t
  third = boundary-third-slope r s t u c d f e sn tn un st su tu we ca cb cu
  same-phase : f ≡ not (c xor d)
  same-phase = boundary-unique-phase r (zipWith _xor_ s t) f (not (c xor d)) e we
    (subst (λ z → Competes (suc r) (codeword (suc r) (z , f)) e) third cu)
    (boundary-third-competes (suc r) s t c d e sn tn st we ca cb)

------------------------------------------------------------------------
-- Exact failure of one error with k strictly closer and t tied competitors.

-- 12 × (positive and negative parts of the inclusion–exclusion polynomial).
plus minus : ℕ → ℕ → ℕ
plus k t = 12 * k + 6 * t + 12 * choose k 3 + 6 * (choose k 2 * t) + 4 * (k * choose t 2) + 3 * choose t 3
minus k t = 12 * choose k 2 + 6 * (k * t) + 4 * choose t 2

-- Some codeword is strictly closer: the decoder fails, contribution 1.
contribution-closer : ∀ k t → suc k + t ≤ 3 → plus (suc k) t ≡ minus (suc k) t + 12
contribution-closer 0 0 _ = refl
contribution-closer 0 1 _ = refl
contribution-closer 0 2 _ = refl
contribution-closer 1 0 _ = refl
contribution-closer 1 1 _ = refl
contribution-closer 2 0 _ = refl
contribution-closer 0 (suc (suc (suc t))) (s≤s (s≤s (s≤s ())))
contribution-closer 1 (suc (suc t)) (s≤s (s≤s (s≤s ())))
contribution-closer 2 (suc t) (s≤s (s≤s (s≤s ())))
contribution-closer (suc (suc (suc k))) t (s≤s (s≤s (s≤s ())))

-- Only ties: 0 is one of t + 1 closest words, failure t/(t + 1).
contribution-ties : ∀ t → t ≤ 3 → suc t * plus 0 t ≡ suc t * minus 0 t + 12 * t
contribution-ties 0 _ = refl
contribution-ties 1 _ = refl
contribution-ties 2 _ = refl
contribution-ties 3 _ = refl
contribution-ties (suc (suc (suc (suc t)))) (s≤s (s≤s (s≤s ())))
