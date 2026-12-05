{-# OPTIONS --safe --without-K #-}
-- Lower bounds on the ML decoding failure of duplicated RM(1,7) for a
-- uniform error of fixed weight, and the refutation of ePrint 2026/461,
-- Theorem 2, Eq. (10) as printed.
--
-- Code: RM(1,7) with every coordinate repeated r times, length n = 128r
-- (`HQC.ReedMullerVectors`). Sent codeword 0; error e of weight w. The 254
-- non-constant codewords c_m have weight 64r; c_m is strictly closer to e
-- than 0 iff |c_m ∧ e| > h = 32r (`closer-fails`), and then every
-- nearest-codeword decoder fails on e, whatever its tie rule.
--
-- Let F = #{e : |e| = w, some c_m strictly closer}. With
--   T(x) = #{e : |e| = w, |e ∧ A| > h, |e ∧ B| > h}   for |A| = |B| = 64r, |A ∧ B| = x,
-- a triple binomial sum (`Probability.PairOverlap.pair-law`), the
-- intersection numbers of `ReedMullerVectors.overlap-codewords` give
--   S = Σ_m #{e : c_m closer}           = 254·T(64r)              (`S-value`),
--   Q = Σ_m Σ_m′ #{e : c_m, c_m′ closer} = 254·T(64r) + 254·T(0) + 64008·T(32r)
--                                                                 (`Q-value`),
-- and `Coding.ChungErdos.Events` gives S² ≤ F·Q and 2ρS + S ≤ ρ(ρ + 1)F + Q.
-- (T(64r) is the paper's N_{w,1}, T(32r) its N_{w,2}, T(0) = 0 for w ≤ 64r.)
--
-- Certificates (`Instances`): at (r, w) = (3, 169) and (1, 52) the printed
-- bound E of Eq. (10) is below F, so P_fail = (failures)/C(n, w) ≥ F/C(n, w)
-- > E/C(n, w): printed 0.0947 against at least 0.6873, and 0.1089
-- against at least 0.7990.
module HQC.ReedMullerFailure where

open import Data.Bool.Base using (Bool; true; false; not; _xor_; _∧_; _∨_; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _≤_; _<_; _≤ᵇ_; _<ᵇ_; _≡ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Nat.Combinatorics using (_C_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_; zipWith)
open import Data.List.Base using (List; []; _∷_; _++_; map; cartesianProduct)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import HQC.ReedMuller using (Symbol)
open import HQC.ReedMullerWeights using (any)
open import HQC.ReedMullerVectors using (len; codeword; meet; non-constant-weight; overlap-codewords)
open import Probability.FixedWeight as FW using (Vector; weight; common; vectors; count; count-cong; choose; choose≡C; upto; weight-cong)
open import Probability.WordMoments using (xor-weight)
open import Probability.PairOverlap using (pair-law; module Regions; weight-parts; common-A; common-B; region₀)
open import Coding.ChungErdos using (module Events)
open import Probability.ListTotals using (total-cartesian)

------------------------------------------------------------------------
-- Generic: the pair count for |A| = |B| = D, |A ∧ B| = x, n = 2D.

-- The pair-law sum with region sizes (x, D − x, D − x, x).
pair-sum : (ℕ → ℕ → Bool) → (D w x : ℕ) → ℕ
pair-sum G D w x = upto (λ i → upto (λ j → upto (λ k →
  if G (i + j) (i + k) ∧ (i + j + k ≤ᵇ w) then choose x i * choose (D ∸ x) j * choose (D ∸ x) k * choose x (w ∸ (i + j + k)) else 0)
  (D ∸ x)) (D ∸ x)) x

private
  ones-weight : ∀ n → weight {n} (λ _ → true) ≡ n
  ones-weight zero = refl
  ones-weight (suc n) = cong suc (ones-weight n)

  ∧-true : ∀ b → (b ∧ true) ≡ b
  ∧-true true = refl
  ∧-true false = refl

module _ {n : ℕ} (A B : Vector n) (D x : ℕ) (wA : weight A ≡ D) (wB : weight B ≡ D) (wAB : common A B ≡ x)
         (n≡ : n ≡ D + D) (x≤D : x ≤ D) where
  open Regions A B

  private
    ones : Vector n
    ones _ = true
    -- |A| = s₀ + s₁, |B| = s₀ + s₂, n = s₀ + s₁ + s₂ + s₃, |A ∧ B| = s₀.
    e₀ : s₀ ≡ x
    e₀ = trans (sym (region₀ A B)) wAB
    eA : s₀ + s₁ ≡ D
    eA = trans (sym (common-A A B ones)) (trans (weight-cong (λ t → ∧-true (A t))) wA)
    eB : s₀ + s₂ ≡ D
    eB = trans (sym (common-B A B ones)) (trans (weight-cong (λ t → ∧-true (B t))) wB)
    eN : s₀ + s₁ + s₂ + s₃ ≡ D + D
    eN = trans (sym (weight-parts A B ones)) (trans (ones-weight n) n≡)
    e₁ : s₁ ≡ D ∸ x
    e₁ = trans (sym (NP.m+n∸m≡n x s₁)) (cong (_∸ x) (trans (cong (_+ s₁) (sym e₀)) eA))
    e₂ : s₂ ≡ D ∸ x
    e₂ = trans (sym (NP.m+n∸m≡n x s₂)) (cong (_∸ x) (trans (cong (_+ s₂) (sym e₀)) eB))
    e₃ : s₃ ≡ x
    e₃ = NP.+-cancelˡ-≡ (D + (D ∸ x)) s₃ x (trans (cong (_+ s₃) lhs) (trans eN (sym rhs)))
      where
      x+ : x + (D ∸ x) ≡ D
      x+ = NP.m+[n∸m]≡n x≤D
      lhs : D + (D ∸ x) ≡ s₀ + s₁ + s₂
      lhs = trans (cong (_+ (D ∸ x)) (sym eA)) (cong ((s₀ + s₁) +_) (sym e₂))
      rhs : D + (D ∸ x) + x ≡ D + D
      rhs = trans (NP.+-assoc D (D ∸ x) x) (cong (D +_) (trans (NP.+-comm (D ∸ x) x) x+))

  -- #{e : |e| = w, G(|e ∧ A|, |e ∧ B|)} = pair-sum G D w x.
  pair-count : ∀ w (G : ℕ → ℕ → Bool) →
    count (λ e → (weight e ≡ᵇ w) ∧ G (common A e) (common B e)) (vectors n) ≡ pair-sum G D w x
  pair-count w G = trans (pair-law A B w G) (sizes e₀ e₁ e₂ e₃)
    where
    sizes : ∀ {a b c d a′ b′ c′ d′} → a ≡ a′ → b ≡ b′ → c ≡ c′ → d ≡ d′ →
      upto (λ i → upto (λ j → upto (λ k → if G (i + j) (i + k) ∧ (i + j + k ≤ᵇ w) then choose a i * choose b j * choose c k * choose d (w ∸ (i + j + k)) else 0) c) b) a
      ≡ upto (λ i → upto (λ j → upto (λ k → if G (i + j) (i + k) ∧ (i + j + k ≤ᵇ w) then choose a′ i * choose b′ j * choose c′ k * choose d′ (w ∸ (i + j + k)) else 0) c′) b′) a′
    sizes refl refl refl refl = refl

------------------------------------------------------------------------
-- The competitors: the 254 non-constant symbols.

Slope : Set
Slope = Σ (Vec Bool 7) (λ s → any s ≡ true)

all-vectors : ∀ k → List (Vec Bool k)
all-vectors zero = [] ∷ []
all-vectors (suc k) = map (false ∷_) (all-vectors k) ++ map (true ∷_) (all-vectors k)

nonzero : ∀ {k} → List (Vec Bool k) → List (Σ (Vec Bool k) (λ s → any s ≡ true))
nonzero [] = []
nonzero (s ∷ ss) with any s in e
... | true = (s , e) ∷ nonzero ss
... | false = nonzero ss

Competitor : Set
Competitor = Slope × Bool

competitors : List Competitor
competitors = cartesianProduct (nonzero (all-vectors 7)) (false ∷ true ∷ [])

symbol : Competitor → Symbol 7
symbol ((s , _) , c) = s , c

-- How two competitors meet: different slopes, complementary, or equal.
different complementary : Competitor → Competitor → Bool
different m m′ = any (zipWith _xor_ (proj₁ (proj₁ m)) (proj₁ (proj₁ m′)))
complementary m m′ = not (different m m′) ∧ (proj₂ m xor proj₂ m′)

------------------------------------------------------------------------
-- Counting: three-valued sums.

private
  [_] : Bool → ℕ
  [ b ] = if b then 1 else 0

  three : ∀ {X : Set} (a b : X → Bool) (P R U : ℕ) xs →
    FW.total (λ z → if a z then P else (if b z then R else U)) xs
      ≡ P * count a xs + R * count (λ z → not (a z) ∧ b z) xs + U * count (λ z → not (a z) ∧ not (b z)) xs
  three a b P R U [] = solve P R U
    where
    solve : ∀ P R U → 0 ≡ P * 0 + R * 0 + U * 0
    solve = solve-∀
  three a b P R U (z ∷ xs) with a z | b z
  ... | true | _ = trans (cong (P +_) (three a b P R U xs)) (step P R U _ _ _)
    where
    step : ∀ P R U x y v → P + (P * x + R * y + U * v) ≡ P * (1 + x) + R * (0 + y) + U * (0 + v)
    step = solve-∀
  ... | false | true = trans (cong (R +_) (three a b P R U xs)) (step P R U _ _ _)
    where
    step : ∀ P R U x y v → R + (P * x + R * y + U * v) ≡ P * (0 + x) + R * (1 + y) + U * (0 + v)
    step = solve-∀
  ... | false | false = trans (cong (U +_) (three a b P R U xs)) (step P R U _ _ _)
    where
    step : ∀ P R U x y v → U + (P * x + R * y + U * v) ≡ P * (0 + x) + R * (0 + y) + U * (1 + v)
    step = solve-∀

------------------------------------------------------------------------
-- The bounds, for r copies and error weight w.

module Bounds (r w : ℕ) (L : List Competitor) where

  n h D : ℕ
  n = len 7 r
  h = 32 * r
  D = 64 * r

  private
    len-pow : ∀ d r → len d r ≡ 2 ^ d * r
    len-pow zero r = sym (NP.+-identityʳ r)
    len-pow (suc d) r = trans (cong₂ _+_ (len-pow d r) (len-pow d r)) (double (2 ^ d) r)
      where
      double : ∀ a r → a * r + a * r ≡ (2 * a) * r
      double = solve-∀
    len-7 : ∀ r → len 7 r ≡ 64 * r + 64 * r
    len-7 r = trans (len-pow 7 r) (eq r)
      where
      eq : ∀ r → 128 * r ≡ 64 * r + 64 * r
      eq = solve-∀

  c : Competitor → Vector n
  c m = codeword r (symbol m)

  -- Both overlaps exceed h.
  both : ℕ → ℕ → Bool
  both a b = (h <ᵇ a) ∧ (h <ᵇ b)

  hit : Vector n → Competitor → Bool
  hit e m = (weight e ≡ᵇ w) ∧ (h <ᵇ common (c m) e)

  open Events hit L (vectors n) public using (Fb; S; Q; events-chung-erdos; events-dawson-sankoff; S-singles; Q-pairs)

  -- T(x).
  T : ℕ → ℕ
  T = pair-sum both D w

  private
    weight-c : ∀ m → weight (c m) ≡ D
    weight-c ((s , e) , k) = non-constant-weight r s k e

    meet-c : ∀ m m′ → common (c m) (c m′) ≡ meet r (symbol m) (symbol m′)
    meet-c ((s , e) , k) ((s′ , e′) , k′) = overlap-codewords r s k s′ k′ e e′

    meet≤D : ∀ m m′ → meet r (symbol m) (symbol m′) ≤ D
    meet≤D ((s , _) , k) ((s′ , _) , k′) with any (zipWith _xor_ s s′) | k xor k′
    ... | true | _ = NP.*-monoˡ-≤ r (NP.≤ᵇ⇒≤ 32 64 _)
      where open import Data.Unit.Base using (tt)
    ... | false | true = z≤n
    ... | false | false = NP.≤-refl

    hits-pair : ∀ m m′ e → (hit e m ∧ hit e m′) ≡ ((weight e ≡ᵇ w) ∧ both (common (c m) e) (common (c m′) e))
    hits-pair m m′ e with weight e ≡ᵇ w
    ... | true = refl
    ... | false = refl

    hits-one : ∀ m e → hit e m ≡ ((weight e ≡ᵇ w) ∧ both (common (c m) e) (common (c m) e))
    hits-one m e with weight e ≡ᵇ w | h <ᵇ common (c m) e
    ... | true | true = refl
    ... | true | false = refl
    ... | false | _ = refl

    pair : ∀ m m′ → count (λ e → hit e m ∧ hit e m′) (vectors n) ≡ T (meet r (symbol m) (symbol m′))
    pair m m′ = trans (count-cong (hits-pair m m′) (vectors n))
      (pair-count (c m) (c m′) D (meet r (symbol m) (symbol m′)) (weight-c m) (weight-c m′) (meet-c m m′) (len-7 r) (meet≤D m m′) w both)

    single : ∀ m → count (λ e → hit e m) (vectors n) ≡ T (meet r (symbol m) (symbol m))
    single m = trans (count-cong (hits-one m) (vectors n))
      (pair-count (c m) (c m) D (meet r (symbol m) (symbol m)) (weight-c m) (weight-c m) (meet-c m m) (len-7 r) (meet≤D m m) w both)

    -- T(meet m m′) by the three cases of `meet`.
    T-meet : ∀ m m′ → T (meet r (symbol m) (symbol m′))
                    ≡ (if different m m′ then T (32 * r) else (if proj₂ m xor proj₂ m′ then T 0 else T (64 * r)))
    T-meet ((s , _) , k) ((s′ , _) , k′) with any (zipWith _xor_ s s′) | k xor k′
    ... | true | _ = refl
    ... | false | true = refl
    ... | false | false = refl

  -- Class sizes on the diagonal and on all pairs.
  diag₁ diag₂ diag₃ off₁ off₂ off₃ : ℕ
  diag₁ = count (λ m → different m m) L
  diag₂ = count (λ m → not (different m m) ∧ (proj₂ m xor proj₂ m)) L
  diag₃ = count (λ m → not (different m m) ∧ not (proj₂ m xor proj₂ m)) L
  off₁ = count (λ p → different (proj₁ p) (proj₂ p)) (cartesianProduct L L)
  off₂ = count (λ p → not (different (proj₁ p) (proj₂ p)) ∧ (proj₂ (proj₁ p) xor proj₂ (proj₂ p))) (cartesianProduct L L)
  off₃ = count (λ p → not (different (proj₁ p) (proj₂ p)) ∧ not (proj₂ (proj₁ p) xor proj₂ (proj₂ p))) (cartesianProduct L L)

  S-value : S ≡ T (32 * r) * diag₁ + T 0 * diag₂ + T (64 * r) * diag₃
  S-value = trans S-singles (trans (FW.total-cong (λ m → trans (single m) (T-meet m m)) L)
    (three (λ m → different m m) (λ m → proj₂ m xor proj₂ m) (T (32 * r)) (T 0) (T (64 * r)) L))

  Q-value : Q ≡ T (32 * r) * off₁ + T 0 * off₂ + T (64 * r) * off₃
  Q-value = trans Q-pairs (trans (FW.total-cong (λ m → FW.total-cong (λ m′ → trans (pair m m′) (T-meet m m′)) L) L)
    (trans (sym (total-cartesian g L L)) (three (λ p → different (proj₁ p) (proj₂ p)) (λ p → proj₂ (proj₁ p) xor proj₂ (proj₂ p)) (T (32 * r)) (T 0) (T (64 * r)) (cartesianProduct L L))))
    where
    g : Competitor × Competitor → ℕ
    g p = if different (proj₁ p) (proj₂ p) then T (32 * r) else (if proj₂ (proj₁ p) xor proj₂ (proj₂ p) then T 0 else T (64 * r))

  -- A strictly closer codeword: |e ⊕ c_m| < |e| when |e ∧ c_m| > h.
  closer-fails : ∀ m (e : Vector n) → h < common (c m) e → weight (λ t → c m t xor e t) < weight e
  closer-fails m e h<x = NP.+-cancelʳ-< (2 * common (c m) e) (weight (λ t → c m t xor e t)) (weight e)
    (subst₂ _<_ (sym (trans (xor-weight (c m) e) (cong (_+ weight e) (weight-c m)))) (NP.+-comm (2 * common (c m) e) (weight e))
      (NP.+-monoˡ-< (weight e) (subst (_< 2 * common (c m) e) (eq r) (NP.*-monoʳ-< 2 h<x))))
    where
    eq : ∀ r → 2 * (32 * r) ≡ 64 * r
    eq = solve-∀

  -- T with fast binomials, for evaluation.
  Tc : ℕ → ℕ
  Tc x = upto (λ i → upto (λ j → upto (λ k →
    if both (i + j) (i + k) ∧ (i + j + k ≤ᵇ w) then (x C i) * ((D ∸ x) C j) * ((D ∸ x) C k) * (x C (w ∸ (i + j + k))) else 0)
    (D ∸ x)) (D ∸ x)) x

  T≡Tc : ∀ x → T x ≡ Tc x
  T≡Tc x = upto-cong (λ i → upto-cong (λ j → upto-cong (λ k → term i j k) (D ∸ x)) (D ∸ x)) x
    where
    upto-cong : ∀ {f g : ℕ → ℕ} → (∀ i → f i ≡ g i) → ∀ N → upto f N ≡ upto g N
    upto-cong e zero = e 0
    upto-cong e (suc N) = cong₂ _+_ (upto-cong e N) (e (suc N))
    term : ∀ i j k → (if both (i + j) (i + k) ∧ (i + j + k ≤ᵇ w) then choose x i * choose (D ∸ x) j * choose (D ∸ x) k * choose x (w ∸ (i + j + k)) else 0)
                   ≡ (if both (i + j) (i + k) ∧ (i + j + k ≤ᵇ w) then (x C i) * ((D ∸ x) C j) * ((D ∸ x) C k) * (x C (w ∸ (i + j + k))) else 0)
    term i j k with both (i + j) (i + k) ∧ (i + j + k ≤ᵇ w)
    ... | false = refl
    ... | true = cong₂ _*_ (cong₂ _*_ (cong₂ _*_ (choose≡C x i) (choose≡C (D ∸ x) j)) (choose≡C (D ∸ x) k)) (choose≡C x (w ∸ (i + j + k)))

  Sv Qv : ℕ
  Sv = Tc (32 * r) * diag₁ + Tc 0 * diag₂ + Tc (64 * r) * diag₃
  Qv = Tc (32 * r) * off₁ + Tc 0 * off₂ + Tc (64 * r) * off₃

  S≡Sv : S ≡ Sv
  S≡Sv = trans S-value (cong₂ _+_ (cong₂ _+_ (cong (_* diag₁) (T≡Tc (32 * r))) (cong (_* diag₂) (T≡Tc 0))) (cong (_* diag₃) (T≡Tc (64 * r))))

  Q≡Qv : Q ≡ Qv
  Q≡Qv = trans Q-value (cong₂ _+_ (cong₂ _+_ (cong (_* off₁) (T≡Tc (32 * r))) (cong (_* off₂) (T≡Tc 0))) (cong (_* off₃) (T≡Tc (64 * r))))

  -- From Dawson–Sankoff: a·ρ(ρ + 1) < (2ρS + S − Q)·M implies a < F·M.
  refute : ∀ ρ a M → a * (ρ * suc ρ) < (2 * ρ * Sv + Sv ∸ Qv) * M → a < Fb * M
  refute ρ a M lt = NP.*-cancelʳ-< (ρ * suc ρ) a (Fb * M)
    (NP.<-≤-trans lt (NP.≤-trans (NP.*-monoˡ-≤ M bound) (NP.≤-reflexive (re (ρ * suc ρ) Fb M))))
    where
    ds : 2 * ρ * Sv + Sv ≤ ρ * suc ρ * Fb + Qv
    ds = subst₂ (λ s q → 2 * ρ * s + s ≤ ρ * suc ρ * Fb + q) S≡Sv Q≡Qv (events-dawson-sankoff ρ)
    bound : 2 * ρ * Sv + Sv ∸ Qv ≤ ρ * suc ρ * Fb
    bound = NP.m≤n+o⇒m∸n≤o (2 * ρ * Sv + Sv) Qv (subst (2 * ρ * Sv + Sv ≤_) (NP.+-comm (ρ * suc ρ * Fb) Qv) ds)
    re : ∀ q f m → q * f * m ≡ f * m * q
    re = solve-∀

------------------------------------------------------------------------
-- The printed Eq. (10) at (r, w), second case:
--   Cn = C(128r, w), U = 254·N₁, K = 254·C(64r, 32r)·C(64r, w − 32r),
--   y = U − Cn > 0, E = Cn − y²/(K − y).
-- `check ρ` holds when the printed case applies, 0 ≤ E, and
-- E·ρ(ρ + 1) < (2ρS + S − Q)·(K − y), so that E < F by `refute`.

module Printed (r w : ℕ) where
  open Bounds r w competitors using (Sv; Qv)
  d h Cn N₁ U K y : ℕ
  d = 64 * r
  h = 32 * r
  Cn = (128 * r) C w
  N₁ = upto (λ u → if (h <ᵇ u) ∧ (u ≤ᵇ d) then (d C u) * (d C (w ∸ u)) else 0) w
  U = 254 * N₁
  K = 254 * ((d C h) * (d C (w ∸ h)))
  y = U ∸ Cn

  E-numerator : ℕ
  E-numerator = Cn * (K ∸ y) ∸ y * y

  -- The printed case applies and 0 ≤ E.
  conditions : Bool
  conditions = (N₁ <ᵇ Cn) ∧ (2 * Cn <ᵇ 2 * U + K) ∧ (Cn <ᵇ U) ∧ (y <ᵇ K) ∧ (y * y ≤ᵇ Cn * (K ∸ y))

  -- E·ρ(ρ + 1)·(K − y) < (2ρS + S − Q)·(K − y), scaled by K − y.
  lhs rhs : ℕ → ℕ
  lhs ρ = E-numerator * (ρ * suc ρ)
  rhs ρ = (2 * ρ * Sv + Sv ∸ Qv) * (K ∸ y)

private
  <ᵇ-true : ∀ m n → (m <ᵇ n) ≡ true → m < n
  <ᵇ-true m n e = NP.<ᵇ⇒< m n (subst Data.Bool.Base.T (sym e) tt)
    where open import Data.Unit.Base using (tt); import Data.Bool.Base

-- At (r, w) = (3, 169) and (1, 52): E·(K − y) < F·(K − y), so
-- E < F ≤ Cn·P_fail (printed E/Cn = 0.0947 and 0.1089; F/Cn ≥ 0.6873 and 0.7990).
module Instances where
  conditions-169 : Printed.conditions 3 169 ≡ true
  conditions-169 = refl

  margin-169 : (Printed.lhs 3 169 2 <ᵇ Printed.rhs 3 169 2) ≡ true
  margin-169 = refl

  printed-below-169 : Printed.E-numerator 3 169 < Bounds.Fb 3 169 competitors * (Printed.K 3 169 ∸ Printed.y 3 169)
  printed-below-169 = Bounds.refute 3 169 competitors 2 (Printed.E-numerator 3 169) (Printed.K 3 169 ∸ Printed.y 3 169)
    (<ᵇ-true (Printed.lhs 3 169 2) (Printed.rhs 3 169 2) margin-169)

  conditions-52 : Printed.conditions 1 52 ≡ true
  conditions-52 = refl

  margin-52 : (Printed.lhs 1 52 3 <ᵇ Printed.rhs 1 52 3) ≡ true
  margin-52 = refl

  printed-below-52 : Printed.E-numerator 1 52 < Bounds.Fb 1 52 competitors * (Printed.K 1 52 ∸ Printed.y 1 52)
  printed-below-52 = Bounds.refute 1 52 competitors 3 (Printed.E-numerator 1 52) (Printed.K 1 52 ∸ Printed.y 1 52)
    (<ᵇ-true (Printed.lhs 1 52 3) (Printed.rhs 1 52 3) margin-52)
