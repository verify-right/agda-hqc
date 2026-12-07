{-# OPTIONS --safe --without-K #-}
-- Fixed-weight high-autocorrelation counts by cyclic runs.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
open import Modular.Base using (modulus)
module HQC.AutocorrelationTail (k : ℕ) (prime : Prime (modulus k)) where

open import Data.Nat.Base using (_∸_; _≤_; _≤ᵇ_; _≡ᵇ_; _*_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; false; T; if_then_else_)
open import Data.Fin.Base as F using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Probability.FixedWeight using (Vector; weight; vectors; count; total; upto; total-cong)
open import HQC.Runs (suc k) using (n; ends; autocorrelation; split)
open import HQC.PairLaw k prime using (ends-sum)
open import HQC.RunCount k using (Shape; run-count)

private
  true⇒T : ∀ {b} → b ≡ true → T b
  true⇒T refl = _

  correlation-minus : ∀ d (x : Vector n) → autocorrelation d x ≡ weight x ∸ ends d x
  correlation-minus d x = sym (trans (cong (_∸ ends d x) (split d x))
    (N.m+n∸n≡m (autocorrelation d x) (ends d x)))

-- The right side sums exact run-class counts; no output-coordinate
-- independence is used. It is an unnormalized finite count.
tail-by-runs : ∀ (d : Fin n) → d ≢ F.zero → ∀ W threshold →
  total (λ x → if weight x ≡ᵇ W then
    (if threshold ≤ᵇ autocorrelation d x then 1 else 0) else 0) (vectors n)
  ≡ upto (λ B → (if threshold ≤ᵇ (W ∸ B) then 1 else 0) * count (Shape W B) (vectors n)) n
tail-by-runs d d≢0 W threshold = trans (total-cong point (vectors n))
  (ends-sum d d≢0 W (λ B → if threshold ≤ᵇ (W ∸ B) then 1 else 0))
  where
  point : ∀ x → (if weight x ≡ᵇ W then
    (if threshold ≤ᵇ autocorrelation d x then 1 else 0) else 0) ≡
    (if weight x ≡ᵇ W then (if threshold ≤ᵇ (W ∸ ends d x) then 1 else 0) else 0)
  point x with weight x ≡ᵇ W in eq
  ... | false = refl
  ... | true = cong (λ z → if threshold ≤ᵇ z then 1 else 0)
    (trans (correlation-minus d x) (cong (_∸ ends d x) (N.≡ᵇ⇒≡ (weight x) W (true⇒T eq))))

-- A positive run class is bounded by the numerator of its run-count
-- formula. This relaxation avoids division in numerical certificates.
run-class-upper : ∀ w r b → k ≡ w Data.Nat.Base.+ r →
  count (Shape (suc w) (suc b)) (vectors n) ≤ n * (Probability.FixedWeight.choose w b * Probability.FixedWeight.choose r b)
run-class-upper w r b eq = N.≤-trans
  (N.m≤n*m (count (Shape (suc w) (suc b)) (vectors n)) (suc b))
  (N.≤-reflexive (run-count w r b eq))

-- A finite family of nonzero shifts: union bound without independence.
module ShiftUnion (W threshold : ℕ) where
  open import Data.Nat.Base using (zero; _+_; _≤_)
  open import Data.List.Base using (List; []; _∷_; map; length)
  open import Data.List.Relation.Unary.All using (All; []; _∷_)
  import Probability.Games as G
  weights : Vector n → ℕ
  weights x = if weight x ≡ᵇ W then 1 else 0
  Pr = G.Pr weights (vectors n)
  any-of = G.any-of weights (vectors n)
  sum-Pr = G.sum-Pr weights (vectors n)

  event : Fin n → Vector n → Bool
  event d x = threshold ≤ᵇ autocorrelation d x

  events : List (Fin n) → List (Vector n → Bool)
  events = map event

  tail : ℕ
  tail = upto (λ B → (if threshold ≤ᵇ (W ∸ B) then 1 else 0) * count (Shape W B) (vectors n)) n

  private
    mass-tail : ∀ d → d ≢ F.zero → Pr (event d) ≡ tail
    mass-tail d nz = trans (total-cong point (vectors n)) (tail-by-runs d nz W threshold)
      where
      point : ∀ x → (if weight x ≡ᵇ W then 1 else 0) * G.[ event d x ] ≡
        (if weight x ≡ᵇ W then (if event d x then 1 else 0) else 0)
      point x with weight x ≡ᵇ W | event d x
      ... | false | false = refl
      ... | false | true = refl
      ... | true | false = refl
      ... | true | true = refl

    sum-tail : ∀ ds → All (λ d → d ≢ F.zero) ds → sum-Pr (events ds) ≡ length ds * tail
    sum-tail [] [] = refl
    sum-tail (d ∷ ds) (nz ∷ rest) = cong₂ _+_ (mass-tail d nz) (sum-tail ds rest)
      where open import Relation.Binary.PropositionalEquality using (cong₂)

  union-tail : ∀ ds → All (λ d → d ≢ F.zero) ds →
    Pr (any-of (events ds)) ≤ length ds * tail
  union-tail ds nz = N.≤-trans (G.union-bound weights (vectors n) (events ds) (any-of (events ds)) (λ x e → e))
    (N.≤-reflexive (sum-tail ds nz))

  -- All nonzero residues, with an explicit completeness witness.
  open import Data.List.Base using (tabulate)
  import Data.List.Properties as LP
  import Data.List.Relation.Unary.All.Properties as AP
  import Data.List.Membership.Propositional.Properties as MP
  open import Data.List.Membership.Propositional using (_∈_)

  nonzero-shifts : List (Fin n)
  nonzero-shifts = tabulate {n = suc k} F.suc

  shifts-nonzero : All (λ d → d ≢ F.zero) nonzero-shifts
  shifts-nonzero = AP.tabulate⁺ {n = suc k} {f = F.suc} (λ i → λ ())

  shifts-complete : ∀ d → d ≢ F.zero → d ∈ nonzero-shifts
  shifts-complete F.zero nz = ⊥-elim (nz refl)
    where open import Data.Empty using (⊥-elim)
  shifts-complete (F.suc i) nz = MP.∈-tabulate⁺ {f = F.suc} i

  all-shifts-tail : Pr (any-of (events nonzero-shifts)) ≤ suc k * tail
  all-shifts-tail = subst (λ z → Pr (any-of (events nonzero-shifts)) ≤ z * tail)
    (LP.length-tabulate {n = suc k} F.suc) (union-tail nonzero-shifts shifts-nonzero)

  -- A high-correlation witness at any nonzero shift triggers the union.
  open import Data.List.Relation.Unary.Any using (here; there)

  private
    member-event : ∀ ds d x → d ∈ ds → event d x ≡ true →
      any-of (events ds) x ≡ true
    member-event (d ∷ ds) .d x (here refl) hit rewrite hit = refl
    member-event (e ∷ ds) d x (there member) hit with event e x
    ... | true = refl
    ... | false = member-event ds d x member hit

  high-correlation-in-union : ∀ d x → d ≢ F.zero → event d x ≡ true →
    any-of (events nonzero-shifts) x ≡ true
  high-correlation-in-union d x nz hit =
    member-event nonzero-shifts d x (shifts-complete d nz) hit

-- Division-free bound on the run-class sum, including the zero-run case.
module DivisionFree (w r threshold : ℕ) (split-size : k ≡ w Data.Nat.Base.+ r)
                    (proper : suc w Data.Nat.Base.< n) where
  open ShiftUnion (suc w) threshold
  open import Data.Nat.Base using (zero; _+_; z≤n)
  open import Probability.FixedWeight using (choose)
  open import HQC.ZeroRuns k prime using (zero-run-class)

  upper-class : ℕ → ℕ
  upper-class zero = 0
  upper-class (suc b) = n * (choose w b * choose r b)

  upper-tail : ℕ
  upper-tail = upto (λ B → (if threshold ≤ᵇ (suc w ∸ B) then 1 else 0) * upper-class B) n

  private
    class-bound : ∀ B → count (Shape (suc w) B) (vectors n) ≤ upper-class B
    class-bound zero = subst (λ z → z ≤ 0) (sym (zero-run-class w proper)) N.≤-refl
    class-bound (suc b) = run-class-upper w r b split-size

    upto-mono : ∀ {f g : ℕ → ℕ} m → (∀ j → f j ≤ g j) → upto f m ≤ upto g m
    upto-mono zero le = le 0
    upto-mono (suc m) le = N.+-mono-≤ (upto-mono m le) (le (suc m))

  tail-upper : tail ≤ upper-tail
  tail-upper = upto-mono n (λ B → N.*-monoʳ-≤ (if threshold ≤ᵇ (suc w ∸ B) then 1 else 0) (class-bound B))

  all-shifts-upper : Pr (any-of (events nonzero-shifts)) ≤ suc k * upper-tail
  all-shifts-upper = N.≤-trans all-shifts-tail (N.*-monoʳ-≤ (suc k) tail-upper)

  -- The standard library computes binomial coefficients by products and
  -- division; this equivalent form avoids expanding Pascal's recursion.
  open import Data.Nat.Combinatorics using (_C_)
  open import Probability.FixedWeight using (choose≡C)
  open import Relation.Binary.PropositionalEquality using (cong₂)

  fast-class : ℕ → ℕ
  fast-class zero = 0
  fast-class (suc b) = n * ((w C b) * (r C b))

  fast-tail : ℕ
  fast-tail = upto (λ B → (if threshold ≤ᵇ (suc w ∸ B) then 1 else 0) * fast-class B) n

  private
    class-fast : ∀ B → upper-class B ≡ fast-class B
    class-fast zero = refl
    class-fast (suc b) = cong (n *_) (cong₂ _*_ (choose≡C w b) (choose≡C r b))

    upto-cong : ∀ m {f g : ℕ → ℕ} → (∀ j → f j ≡ g j) → upto f m ≡ upto g m
    upto-cong zero eq = eq 0
    upto-cong (suc m) eq = cong₂ _+_ (upto-cong m eq) (eq (suc m))

  upper-tail-fast : upper-tail ≡ fast-tail
  upper-tail-fast = upto-cong n (λ B → cong ((if threshold ≤ᵇ (suc w ∸ B) then 1 else 0) *_) (class-fast B))

  upto-truncate : ∀ (f : ℕ → ℕ) a d →
    (∀ j → a Data.Nat.Base.< j → f j ≡ 0) → upto f (a + d) ≡ upto f a
  upto-truncate f a zero zeroes rewrite N.+-identityʳ a = refl
  upto-truncate f a (suc d) zeroes rewrite N.+-suc a d =
    trans (cong (_+ f (suc (a + d))) (upto-truncate f a d zeroes))
      (trans (cong (upto f a +_) (zeroes (suc (a + d)) (Data.Nat.Base.s≤s (N.m≤m+n a d))))
        (N.+-identityʳ (upto f a)))

  private
    open import Data.Empty using (⊥-elim)
    open import Data.Unit.Base using (tt)

    gate-zero : ∀ a j → (threshold ≤ᵇ (suc w ∸ suc a)) ≡ false →
      a Data.Nat.Base.< j →
      (if threshold ≤ᵇ (suc w ∸ j) then 1 else 0) * fast-class j ≡ 0
    gate-zero a j guard a<j with threshold ≤ᵇ (suc w ∸ j) in test
    ... | false = refl
    ... | true = ⊥-elim (subst T guard (N.≤⇒≤ᵇ (N.≤-trans
      (N.≤ᵇ⇒≤ threshold (suc w ∸ j) (subst T (sym test) tt))
      (N.∸-monoʳ-≤ (suc w) a<j))))

  fast-tail-truncate : ∀ a d → n ≡ a + d →
    (threshold ≤ᵇ (suc w ∸ suc a)) ≡ false →
    fast-tail ≡ upto (λ B → (if threshold ≤ᵇ (suc w ∸ B) then 1 else 0) * fast-class B) a
  fast-tail-truncate a d n≡ guard = trans
    (cong (upto (λ B → (if threshold ≤ᵇ (suc w ∸ B) then 1 else 0) * fast-class B)) n≡)
    (upto-truncate _ a d (λ j → gate-zero a j guard))

  all-shifts-truncated : ∀ a d → n ≡ a + d →
    (threshold ≤ᵇ (suc w ∸ suc a)) ≡ false →
    Pr (any-of (events nonzero-shifts)) ≤
    suc k * upto (λ B → (if threshold ≤ᵇ (suc w ∸ B) then 1 else 0) * fast-class B) a
  all-shifts-truncated a d n≡ guard = N.≤-trans all-shifts-upper
    (N.≤-reflexive (cong (suc k *_) (trans upper-tail-fast (fast-tail-truncate a d n≡ guard))))

  -- Keep the finite event count opaque when specializing a large modulus.
  opaque
    all-shifts-count : ℕ
    all-shifts-count = Pr (any-of (events nonzero-shifts))

    all-shifts-count-def : all-shifts-count ≡ Pr (any-of (events nonzero-shifts))
    all-shifts-count-def = refl

  all-shifts-truncated-opaque : ∀ a d → n ≡ a + d →
    (threshold ≤ᵇ (suc w ∸ suc a)) ≡ false →
    all-shifts-count ≤
    suc k * upto (λ B → (if threshold ≤ᵇ (suc w ∸ B) then 1 else 0) * fast-class B) a
  all-shifts-truncated-opaque a d n≡ guard =
    subst (λ z → z ≤ suc k * upto (λ B → (if threshold ≤ᵇ (suc w ∸ B) then 1 else 0) * fast-class B) a)
      (sym all-shifts-count-def) (all-shifts-truncated a d n≡ guard)
