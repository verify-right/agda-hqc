{-# OPTIONS --safe --without-K #-}
-- The number of words on the n-cycle with given weight and number of runs.
--
-- For a word x of length n with W ones and Z = n − W zeros, W, Z ≥ 1, and
-- B ≥ 1,
--   B·#{x : |x| = W, runs(x) = B} = n·C(W − 1, B − 1)·C(Z − 1, B − 1)
-- (`run-count`), the classical count of w-subsets of the n-cycle with B
-- runs. Two steps:
--   * Double counting (`ends-at-zero`): summing runs(x) over the words
--     counts pairs (x, t) with a run of x ending at t. Rotations permute
--     the words and preserve weight and runs, so every t contributes as
--     much as t = 0: B·N = n·#{x : x₀ = 1, x₁ = 0, |x| = W, runs(x) = B}.
--   * A word with x₀ = 1 has runs(x) = descents(x) (`runs-descents`,
--     from the cyclic successor t ⊕ 1), and removing its first letter
--     leaves a word that starts with 0, with W − 1 ones and B − 1 descents,
--     counted by agda-probability `Descents.starting-zero`.
open import Data.Nat.Base using (ℕ; suc)
module HQC.RunCount (m : ℕ) where

open import Data.Nat.Base using (zero; _+_; _*_; _%_; _≡ᵇ_; _<_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
import Data.Nat.DivMod as D
open import Data.Bool.Base using (Bool; true; false; not; _∧_; _xor_; if_then_else_)
open import Data.Fin.Base as F using (Fin; toℕ)
import Data.Fin.Properties as FP
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.List.Base using (List; []; _∷_; map)
import Data.Bool.Properties as BP
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Probability.FixedWeight using (Vector; cons; tail; weight; weight-cong; choose)
open import Probability.Descents using (descents)
import Fourier.CyclicGroup (suc m) as Cyclic
open Cyclic using (_⊕_; wrap; neg)
open import HQC.Runs (suc m) using (n; runs; ends)

------------------------------------------------------------------------
-- The cyclic successor, by recursion on the length.

-- The last letter.
last : ∀ {k} → Vector (suc k) → Bool
last {zero} v = v F.zero
last {suc k} v = last (tail v)

private
  lift : ∀ {k} → Fin (suc k) → Fin (suc (suc k))
  lift F.zero = F.zero
  lift (F.suc s) = F.suc (F.suc s)

-- t + 1 mod (m + 1).
succ : ∀ {k} → Fin (suc k) → Fin (suc k)
succ {zero} t = t
succ {suc k} F.zero = F.suc F.zero
succ {suc k} (F.suc t) = lift (succ t)

-- If a and b agree off the first letter, the "ends" of a against b,
-- #{t : aₜ = 1, b_{t+1} = 0}, are the descents of a plus the wrap term.
wrap-ends : ∀ {k} (a b : Vector (suc k)) → (∀ s → a (F.suc s) ≡ b (F.suc s)) →
  weight (λ t → a t ∧ not (b (succ t))) ≡ descents a + (if last a ∧ not (b F.zero) then 1 else 0)
wrap-ends {zero} a b agree = NP.+-identityʳ _
wrap-ends {suc k} a b agree =
  trans (cong₂ _+_ (cong (λ c → if a F.zero ∧ not c then 1 else 0) (sym (agree F.zero)))
                   (trans (weight-cong {suc k} (λ s → cong (λ c → a (F.suc s) ∧ not c) (at-lift (succ s))))
                          (wrap-ends (tail a) b′ (λ s → agree (F.suc s)))))
        (sym (NP.+-assoc (if a F.zero ∧ not (a (F.suc F.zero)) then 1 else 0) (descents (tail a)) _))
  where
  b′ : Vector (suc k)
  b′ = cons (b F.zero) (λ s → b (F.suc (F.suc s)))
  at-lift : ∀ s → b (lift s) ≡ b′ s
  at-lift F.zero = refl
  at-lift (F.suc s) = refl

-- succ is t + 1 mod (m + 1).
toℕ-succ : ∀ {k} (t : Fin (suc k)) → toℕ (succ t) ≡ suc (toℕ t) % suc k
toℕ-succ {zero} F.zero = refl
toℕ-succ {suc k} F.zero = refl
toℕ-succ {suc k} (F.suc t) with succ t | toℕ-succ t | NP.m≤n⇒m<n∨m≡n (FP.toℕ≤pred[n] t)
... | F.zero | e | inj₁ t<m = ⊥-elim (NP.0≢1+n (trans e (D.m<n⇒m%n≡m (s≤s t<m))))
... | F.zero | e | inj₂ t≡m = sym (trans (cong (λ j → suc (suc j) % suc (suc k)) t≡m) (D.n%n≡0 (suc (suc k))))
... | F.suc s | e | inj₁ t<m = trans (cong (λ k → suc (suc k)) (NP.suc-injective (trans e (D.m<n⇒m%n≡m (s≤s t<m)))))
                                     (sym (D.m<n⇒m%n≡m (s≤s (s≤s t<m))))
... | F.suc s | e | inj₂ t≡m = ⊥-elim (NP.1+n≢0 (trans e (trans (cong (λ j → suc j % suc k) t≡m) (D.n%n≡0 (suc k)))))

------------------------------------------------------------------------
-- On the n-cycle.

-- t ⊕ 1 is the cyclic successor.
successor : ∀ t → t ⊕ wrap 1 ≡ succ t
successor t = FP.toℕ-injective (trans (Cyclic.repr (toℕ t + toℕ (wrap 1)))
  (trans (cong (λ k → (toℕ t + k) % n) (Cyclic.repr 1))
  (trans (trans (D.%-distribˡ-+ (toℕ t) (1 % n) n) (trans (cong (λ k → (toℕ t % n + k) % n) (D.m%n%n≡m%n 1 n)) (sym (D.%-distribˡ-+ (toℕ t) 1 n))))
  (trans (cong (_% n) (NP.+-comm (toℕ t) 1)) (sym (toℕ-succ t))))))

-- runs(x) = descents(x) + [x_{n−1} = 1, x₀ = 0].
runs-descents : ∀ x → runs x ≡ descents x + (if last x ∧ not (x F.zero) then 1 else 0)
runs-descents x = trans (weight-cong {n} (λ t → cong (λ i → x t ∧ not (x i)) (successor t))) (wrap-ends x x (λ _ → refl))

------------------------------------------------------------------------
-- Rotations.

open import Data.Fin.Permutation using (Permutation; permutation; _⟨$⟩ʳ_)
open import Probability.FixedWeight using (vectors; count; total; count-total; count-cong; weight-permute; count-none)
open import Probability.WordSums using (count-permute)
open import Probability.Descents using (starting; starting-zero)

private
  identityʳ : ∀ s → s ⊕ F.zero ≡ s
  identityʳ s = trans (Cyclic.comm s F.zero) (Cyclic.eta s)

  -- s ↦ s ⊕ t.
  rotation : Fin n → Permutation n n
  rotation t = permutation (_⊕ t) (_⊕ neg t)
    (λ s → trans (Cyclic.assoc s (neg t) t) (trans (cong (s ⊕_) (Cyclic.inv t)) (identityʳ s)))
    (λ s → trans (Cyclic.assoc s t (neg t)) (trans (cong (s ⊕_) (trans (Cyclic.comm t (neg t)) (Cyclic.inv t))) (identityʳ s)))

  -- (s ⊕ 1) ⊕ t = (s ⊕ t) ⊕ 1.
  swap : ∀ s t → (s ⊕ wrap 1) ⊕ t ≡ (s ⊕ t) ⊕ wrap 1
  swap s t = trans (Cyclic.assoc s (wrap 1) t) (trans (cong (s ⊕_) (Cyclic.comm (wrap 1) t)) (sym (Cyclic.assoc s t (wrap 1))))

runs-rotate : ∀ t (x : Vector n) → runs (λ s → x (s ⊕ t)) ≡ runs x
runs-rotate t x = trans (weight-cong {n} (λ s → cong (λ i → x (s ⊕ t) ∧ not (x i)) (swap s t)))
                        (weight-permute (rotation t) (λ u → x u ∧ not (x (u ⊕ wrap 1))))

runs-cong : ∀ {x y : Vector n} → (∀ i → x i ≡ y i) → runs x ≡ runs y
runs-cong e = weight-cong {n} (λ t → cong₂ (λ a b → a ∧ not b) (e t) (e (t ⊕ wrap 1)))

-- Rotating a word preserves its weight.
weight-rotate : ∀ t (x : Vector n) → weight (λ s → x (s ⊕ t)) ≡ weight x
weight-rotate t x = weight-permute (rotation t) x

-- |x ⊕ rot_d x| = 2·E(d): the ones of x leaving and entering under the
-- shift are equally many, since rotation preserves weight. For d = 1 this
-- is 2·runs(x); in HQC it is the weight of the column sum of two rotated
-- rows of the key matrix.
xor-ends : ∀ d (x : Vector n) → weight (λ t → x t xor x (t ⊕ d)) ≡ 2 * ends d x
xor-ends d x =
  trans (parts x (λ t → x (t ⊕ d)))
  (cong (ends d x +_) (trans (sym (NP.+-identityʳ _)) (cong (_+ 0) entering)))
  where
  parts : ∀ {k} (a b : Vector k) → weight (λ t → a t xor b t) ≡ weight (λ t → a t ∧ not (b t)) + weight (λ t → not (a t) ∧ b t)
  parts {zero} a b = refl
  parts {suc k} a b with a F.zero | b F.zero
  ... | false | false = parts (λ t → a (F.suc t)) (λ t → b (F.suc t))
  ... | true | true = parts (λ t → a (F.suc t)) (λ t → b (F.suc t))
  ... | true | false = cong suc (parts (λ t → a (F.suc t)) (λ t → b (F.suc t)))
  ... | false | true = trans (cong suc (parts (λ t → a (F.suc t)) (λ t → b (F.suc t)))) (sym (NP.+-suc _ _))
  split₂ : ∀ {k} (a b : Vector k) → weight b ≡ weight (λ t → a t ∧ b t) + weight (λ t → not (a t) ∧ b t)
  split₂ {zero} a b = refl
  split₂ {suc k} a b with a F.zero | b F.zero
  ... | true | false = split₂ (λ t → a (F.suc t)) (λ t → b (F.suc t))
  ... | false | false = split₂ (λ t → a (F.suc t)) (λ t → b (F.suc t))
  ... | true | true = cong suc (split₂ (λ t → a (F.suc t)) (λ t → b (F.suc t)))
  ... | false | true = trans (cong suc (split₂ (λ t → a (F.suc t)) (λ t → b (F.suc t)))) (sym (NP.+-suc _ _))
  A = weight (λ t → x t ∧ x (t ⊕ d))
  entering : weight (λ t → not (x t) ∧ x (t ⊕ d)) ≡ ends d x
  entering = NP.+-cancelˡ-≡ A _ _
    (trans (sym (split₂ x (λ t → x (t ⊕ d))))
    (trans (weight-rotate d x) (HQC.Runs.split (suc m) d x)))
    where import HQC.Runs


------------------------------------------------------------------------
-- Double counting.

-- Words of weight W with B runs.
Shape : ℕ → ℕ → Vector n → Bool
Shape W B x = (weight x ≡ᵇ W) ∧ (runs x ≡ᵇ B)

-- A run of x ends at t.
EndsAt : Vector n → Fin n → Bool
EndsAt x t = x t ∧ not (x (t ⊕ wrap 1))

private
  -- Σ_{t < k} f(t).
  sumFin : ∀ {k} → (Fin k → ℕ) → ℕ
  sumFin {zero} f = 0
  sumFin {suc k} f = f F.zero + sumFin (λ t → f (F.suc t))

  sumFin-constant : ∀ k c → sumFin {k} (λ _ → c) ≡ k * c
  sumFin-constant zero c = refl
  sumFin-constant (suc k) c = cong (c +_) (sumFin-constant k c)

  sumFin-cong : ∀ {k} {f g : Fin k → ℕ} → (∀ t → f t ≡ g t) → sumFin f ≡ sumFin g
  sumFin-cong {zero} e = refl
  sumFin-cong {suc k} e = cong₂ _+_ (e F.zero) (sumFin-cong (λ t → e (F.suc t)))

  total-zero : ∀ {A : Set} (xs : List A) → total (λ _ → 0) xs ≡ 0
  total-zero [] = refl
  total-zero (x ∷ xs) = total-zero xs

  -- Σ_x Σ_t h(x, t) = Σ_t #{x : h(x, t)}.
  exchange : ∀ {k} {A : Set} (h : A → Fin k → Bool) xs →
    total (λ x → weight (λ t → h x t)) xs ≡ sumFin (λ t → count (λ x → h x t) xs)
  exchange {zero} h xs = total-zero xs
  exchange {suc k} h xs =
    trans (Probability.FixedWeight.total-+ (λ x → if h x F.zero then 1 else 0) (λ x → weight (λ t → h x (F.suc t))) xs)
          (cong₂ _+_ (sym (count-total (λ x → h x F.zero) xs)) (exchange (λ x t → h x (F.suc t)) xs))
    where import Probability.FixedWeight

  weight-false : ∀ {k} → weight {k} (λ _ → false) ≡ 0
  weight-false {zero} = refl
  weight-false {suc k} = weight-false {k}

  -- B·[shape] = Σ_t [shape ∧ run ends at t].
  per-word : ∀ W B (x : Vector n) → B * (if Shape W B x then 1 else 0) ≡ weight (λ t → Shape W B x ∧ EndsAt x t)
  per-word W B x with weight x ≡ᵇ W | runs x ≡ᵇ B in e
  ... | false | _ = trans (NP.*-zeroʳ B) (sym (weight-false {n}))
  ... | true | false = trans (NP.*-zeroʳ B) (sym (weight-false {n}))
  ... | true | true = trans (NP.*-identityʳ B) (sym (NP.≡ᵇ⇒≡ (runs x) B (subst Data.Bool.Base.T (sym e) _)))
    where import Data.Bool.Base

  total-scale : ∀ {A : Set} c (g : A → ℕ) xs → c * total g xs ≡ total (λ x → c * g x) xs
  total-scale c g [] = NP.*-zeroʳ c
  total-scale c g (x ∷ xs) = trans (NP.*-distribˡ-+ c (g x) (total g xs)) (cong (c * g x +_) (total-scale c g xs))

  shape-cong : ∀ W B {x y : Vector n} → (∀ i → x i ≡ y i) → Shape W B x ≡ Shape W B y
  shape-cong W B e = cong₂ (λ a b → (a ≡ᵇ W) ∧ (b ≡ᵇ B)) (weight-cong {n} e) (runs-cong e)

  zero-left : ∀ t → F.zero ⊕ t ≡ t
  zero-left = Cyclic.eta

  -- Rotating by t moves a run end at 0 to a run end at t.
  rotate-end : ∀ W B t → count (λ x → Shape W B x ∧ EndsAt x t) (vectors n) ≡ count (λ x → Shape W B x ∧ EndsAt x F.zero) (vectors n)
  rotate-end W B t =
    trans (count-cong (λ x → cong₂ _∧_ (sym (trans (cong₂ (λ a b → (a ≡ᵇ W) ∧ (b ≡ᵇ B)) (weight-permute (rotation t) x) (runs-rotate t x)) refl))
                                       (sym (cong₂ (λ i j → x i ∧ not (x j)) (zero-left t) (trans (swap F.zero t) (cong (_⊕ wrap 1) (zero-left t))))))
                      (vectors n))
          (count-permute (rotation t) (λ y → Shape W B y ∧ EndsAt y F.zero)
            (λ e → cong₂ _∧_ (shape-cong W B e) (cong₂ (λ a b → a ∧ not b) (e F.zero) (e (F.zero ⊕ wrap 1)))))

-- B·#{x : |x| = W, runs(x) = B} = n·#{x : |x| = W, runs(x) = B, a run ends at 0}.
ends-at-zero : ∀ W B → B * count (Shape W B) (vectors n) ≡ n * count (λ x → Shape W B x ∧ EndsAt x F.zero) (vectors n)
ends-at-zero W B =
  trans (cong (B *_) (count-total (Shape W B) (vectors n)))
  (trans (total-scale B _ (vectors n))
  (trans (Probability.FixedWeight.total-cong (per-word W B) (vectors n))
  (trans (exchange (λ x t → Shape W B x ∧ EndsAt x t) (vectors n))
  (trans (sumFin-cong (rotate-end W B))
         (sumFin-constant n (count (λ x → Shape W B x ∧ EndsAt x F.zero) (vectors n)))))))
  where import Probability.FixedWeight

------------------------------------------------------------------------
-- Words with a run ending at 0.

private
  one : F.zero ⊕ wrap 1 ≡ F.suc F.zero
  one = trans (zero-left (wrap 1)) (FP.toℕ-injective (Cyclic.repr 1))

  shape-after : ∀ w b c W d L →
    (((suc W ≡ᵇ suc w) ∧ ((((if not c then 1 else 0) + d) + (if L ∧ false then 1 else 0)) ≡ᵇ suc b)) ∧ not c)
      ≡ (not c ∧ ((W ≡ᵇ w) ∧ (d ≡ᵇ b)))
  shape-after w b true W d L = BP.∧-zeroʳ _
  shape-after w b false W d L rewrite BP.∧-zeroʳ L | NP.+-identityʳ d = BP.∧-identityʳ _

  count-cons : ∀ {k} (p : Vector (suc k) → Bool) →
    count p (vectors (suc k)) ≡ count (λ v → p (cons false v)) (vectors k) + count (λ v → p (cons true v)) (vectors k)
  count-cons {k} p = trans (Probability.FixedWeight.count-++ p (map (cons false) (vectors k)) (map (cons true) (vectors k)))
    (cong₂ _+_ (Probability.FixedWeight.count-map p (cons false) (vectors k)) (Probability.FixedWeight.count-map p (cons true) (vectors k)))
    where import Probability.FixedWeight

-- Removing the first letter: words of length m + 2 with W + 1 ones and
-- B + 1 runs, one of them ending at 0, are words of length m + 1 that
-- start with 0, with W ones and B descents.
end-at-zero : ∀ w b → count (λ x → Shape (suc w) (suc b) x ∧ EndsAt x F.zero) (vectors n) ≡ starting false m w b
end-at-zero w b =
  trans (count-cons {suc m} _)
  (trans (cong₂ _+_ (count-none _ (λ y → BP.∧-zeroʳ (Shape (suc w) (suc b) (cons false y))) (vectors (suc m)))
                    (count-cong (λ y → per y) (vectors (suc m))))
         refl)
  where
  per : ∀ (y : Vector (suc m)) →
    (Shape (suc w) (suc b) (cons true y) ∧ EndsAt (cons true y) F.zero) ≡ (not (y F.zero) ∧ ((weight y ≡ᵇ w) ∧ (descents y ≡ᵇ b)))
  per y = trans (cong₂ (λ r i → ((suc (weight y) ≡ᵇ suc w) ∧ (r ≡ᵇ suc b)) ∧ (true ∧ not (cons true y i)))
                       (runs-descents (cons true y)) one)
                (shape-after w b (y F.zero) (weight y) (descents y) (last (cons true y)))

-- The run count: with W = w + 1 ones, Z = r + 1 zeros and B = b + 1 runs,
-- B·#{x : |x| = W, runs(x) = B} = n·C(W − 1, B − 1)·C(Z − 1, B − 1).
run-count : ∀ w r b → m ≡ w + r →
  suc b * count (Shape (suc w) (suc b)) (vectors n) ≡ n * (choose w b * choose r b)
run-count w r b e =
  trans (ends-at-zero (suc w) (suc b))
        (cong (n *_) (trans (end-at-zero w b) (subst (λ k → starting false k w b ≡ choose w b * choose r b) (sym e) (starting-zero w r b))))
