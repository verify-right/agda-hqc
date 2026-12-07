{-# OPTIONS --safe --without-K #-}
module HQC.BMInvariant where

open import HQC.Byte
open import HQC.Field using (Distinct; inverse-law; isZero-sound)
open import HQC.BMRegisters
import HQC.BMRecurrence as Rec
open import HQC.BMFiniteConvolution using (finite-fit)
open import HQC.Evaluator using (checks)
open import HQC.PolynomialAction using (Stream)
open import HQC.TruncatedSeries using (unit; delay; past; sample)
import HQC.SyndromeDecoder as S
import HQC.ReedSolomon as RS
private module R = RS.L
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _<_; _≤_; _<ᵇ_; z≤n; s≤s; s≤s⁻¹)
import Data.Nat.Properties as N
open import Data.Bool.Base using (true; false; T)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; head; tail)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

-- The backup is conceptually unbounded. Its image in the executable
-- register loses high coefficients; those coefficients are only used after
-- a nonzero discrepancy, when the degree bound proves they fit.
module General (s : ℕ) (y : Stream) where

  Vanishes : ℕ → ℕ → Stream → Set
  Vanishes d m f = ∀ j → d ≤ j → j < m → pair f y j ≡ 0𝔽

  record Connection (m d : ℕ) (f : Stream) : Set where
    field
      norm : f 0 ≡ 1𝔽
      degree : Beyond (suc d) f
      small : d ≤ s
      zeros-before : Vanishes d m f
  open Connection

  record Backup (m b : ℕ) (g : Stream) (old : Byte) : Set where
    field
      no-head : g 0 ≡ 0𝔽
      order : Beyond (suc b) g
      zeros-before-pivot : Vanishes b m g
      pivot : b ≤ m → pair g y m ≡ old
      invertible : old ≢ 0𝔽
  open Backup

  record Answer (t end : ℕ) (v : Vec Byte (suc t)) : Set where
    constructor solution
    field
      d : ℕ
      f : Stream
      valid : Connection end d f
      register : v ≡ prefix (suc t) f

  Fit : ℕ → Set
  Fit end = ∀ {m d b f} → m < end → Connection m d f → d + b ≡ suc m → pair f y m ≢ 0𝔽 → b ≤ s

  private
    shifted-degree : ∀ {b f} → Beyond (suc b) f → Beyond (suc (suc b)) (delay f)
    shifted-degree bd (suc j) (s≤s le) = bd j le

    shifted-zeros : ∀ {b m f} → Vanishes b m f → Vanishes (suc b) (suc m) (delay f)
    shifted-zeros {f = f} zs (suc j) (s≤s lo) (s≤s hi) = trans (pair-shift f y j) (zs j lo hi)

    next-backup : ∀ {m b g old} → Backup m b g old → Backup (suc m) (suc b) (delay g) old
    next-backup {m} {g = g} h = record { no-head = refl ; order = shifted-degree (order h)
      ; zeros-before-pivot = shifted-zeros (zeros-before-pivot h)
      ; pivot = λ le → trans (pair-shift g y m) (pivot h (s≤s⁻¹ le)) ; invertible = invertible h }

    save : ∀ {m d f a} → Connection m d f → a ≡ pair f y m → a ≢ 0𝔽 → Backup (suc m) (suc d) (delay f) a
    save {m} {f = f} c eq neq = record { no-head = refl ; order = shifted-degree (degree c)
      ; zeros-before-pivot = shifted-zeros (zeros-before c) ; pivot = λ _ → trans (pair-shift f y m) (sym eq) ; invertible = neq }

    extend : ∀ {m d f} → Connection m d f → pair f y m ≡ 0𝔽 → Connection (suc m) d f
    extend {m} {d} {f} c done = record { norm = norm c ; degree = degree c ; small = small c ; zeros-before = rows }
      where
      rows : Vanishes d (suc m) f
      rows j lo hi with N.m≤n⇒m<n∨m≡n (s≤s⁻¹ hi)
      ... | inj₁ lt = zeros-before c j lo lt
      ... | inj₂ refl = done

    correct-pivot : ∀ a old → old ≢ 0𝔽 → a ⊕ ((a ⊗ inverse old) ⊗ old) ≡ 0𝔽
    correct-pivot a old nz₀ = trans (cong (a ⊕_) (trans (R.*-assoc a (inverse old) old)
      (trans (cong (a ⊗_) (trans (R.*-comm (inverse old) old) (inverse-law old nz₀))) (R.*-identityʳ a)))) (R.-‿inverseʳ a)

    improve : ∀ {m d b f g old} (c : Connection m d f) (h : Backup m b g old) a →
      a ≡ pair f y m → ∀ D → d ≤ D → b ≤ D → D ≤ s → Connection (suc m) D (update (a ⊗ inverse old) f g)
    improve {m} {d} {b} {f} {g} {old} c h a eq D d≤ b≤ ok =
      record { norm = trans (cong₂ _⊕_ (norm c) (trans (cong (q ⊗_) (no-head h)) (R.zeroʳ q))) (R.+-identityʳ 1𝔽)
             ; degree = λ j lt → trans (cong₂ _⊕_ (degree c j (N.≤-trans (s≤s d≤) lt))
                 (trans (cong (q ⊗_) (order h j (N.≤-trans (s≤s b≤) lt))) (R.zeroʳ q))) refl
             ; small = ok ; zeros-before = rows }
      where
      q = a ⊗ inverse old
      rows : Vanishes D (suc m) (update q f g)
      rows j lo hi with N.m≤n⇒m<n∨m≡n (s≤s⁻¹ hi)
      ... | inj₁ lt = trans (pair-update q f g y j) (trans (cong₂ _⊕_ (zeros-before c j (N.≤-trans d≤ lo) lt)
        (trans (cong (q ⊗_) (zeros-before-pivot h j (N.≤-trans b≤ lo) lt)) (R.zeroʳ q))) refl)
      ... | inj₂ refl = trans (pair-update q f g y m) (trans (cong₂ _⊕_ (sym eq) (cong (q ⊗_) (pivot h (N.≤-trans b≤ lo)))) (correct-pivot a old (invertible h)))

    raw : ∀ t f m → Byte
    raw t f m = y m ⊕ S.inner (tail (prefix (suc t) f)) (past y m)

    active : ∀ a → isZero a ≡ false → a ≢ 0𝔽
    active .0𝔽 () refl

    walk : ∀ t → s ≤ t → ∀ k m end → k + m ≡ end → Fit end → ∀ d f b g old → Connection m d f → Backup m b g old →
      d + b ≡ suc m → Answer t end (S.run (sample y m k) (past y m) (prefix (suc t) f) d (prefix (suc t) g) b old)
    walk t cap zero m .m refl fit d f b g old c h balance = solution d f c refl
    walk t cap (suc k) m end end-eq fit d f b g old c h balance with isZero (raw t f m) in test
    ... | true rewrite prefix-shift t g =
      walk t cap k (suc m) end again fit d f (suc b) (delay g) old (extend c (trans (sym correct) (isZero-sound _ test))) (next-backup h) next-balance
      where
      again = trans (N.+-suc k m) end-eq
      next-balance = trans (N.+-suc d b) (cong suc balance)
      correct = discrepancy t f (norm c) (λ j lt → degree c j (N.≤-trans (s≤s (N.≤-trans (small c) cap)) lt)) y m
    ... | false with d <ᵇ b in cmp
    ...   | true rewrite prefix-update (suc t) (raw t f m ⊗ inverse old) f g | prefix-shift t f = walk t cap k (suc m) end again fit b next (suc d) (delay f) a
        (improve c h a correct b (N.<⇒≤ (N.<ᵇ⇒< d b (subst T (sym cmp) tt))) N.≤-refl
          (fit before-end c balance (λ eq → active a test (trans correct eq))))
        (save c correct (active a test)) (trans (N.+-suc b d) (cong suc (trans (N.+-comm b d) balance)))
      where
      a = raw t f m
      q = a ⊗ inverse old
      next = update q f g
      correct = discrepancy t f (norm c) (λ j lt → degree c j (N.≤-trans (s≤s (N.≤-trans (small c) cap)) lt)) y m
      again = trans (N.+-suc k m) end-eq
      before-end : m < end
      before-end = subst (m <_) end-eq (N.m<n+m m (s≤s z≤n))
    ...   | false rewrite prefix-update (suc t) (raw t f m ⊗ inverse old) f g | prefix-shift t g = walk t cap k (suc m) end again fit d next (suc b) (delay g) old
        (improve c h a correct d N.≤-refl (N.≮⇒≥ (λ lt → subst T cmp (N.<⇒<ᵇ lt))) (small c)) (next-backup h)
        (trans (N.+-suc d b) (cong suc balance))
      where
      a = raw t f m
      q = a ⊗ inverse old
      next = update q f g
      correct = discrepancy t f (norm c) (λ j lt → degree c j (N.≤-trans (s≤s (N.≤-trans (small c) cap)) lt)) y m
      again = trans (N.+-suc k m) end-eq

  solve : ∀ t → s ≤ t → ∀ count → Fit count → Answer t count (S.locator t (sample y 0 count))
  solve t cap count fit rewrite start t | prefix-shift t unit =
    walk t cap count 0 count (N.+-identityʳ count) fit 0 unit 1 (delay unit) 1𝔽
      (record { norm = refl ; degree = λ { (suc j) _ → refl } ; small = z≤n ; zeros-before = λ _ _ () })
      (record { no-head = refl ; order = λ { (suc (suc j)) (s≤s (s≤s h)) → refl ; (suc zero) (s≤s ()) } ; zeros-before-pivot = λ _ _ () ; pivot = λ () ; invertible = λ () }) refl

-- The original locator interface keeps the finite-syndrome argument.
module Sequence {s} (xs es : Vec Byte s) (ds : Distinct xs) (nz : ∀ i → lookup xs i ≢ 0𝔽) where
  y = checks xs es
  module Core = General s y
  open Core public hiding (solve)
  open Connection

  private
    stable : ∀ {m d f} (c : Connection m d f) → d + s ≤ m → ∀ j → d ≤ j → pair f y j ≡ 0𝔽
    stable {m} {d} {f} c enough j lo = trans (sym (cong (pair f y) pos))
      (trans (sym (realise (suc d) f (degree c) y _)) (Rec.Sequence.finite-recurrence xs es ds nz p first (j ∸ d)))
      where
      p = prefix (suc d) f
      pos = N.m+[n∸m]≡n lo
      first : ∀ i → i < s → HQC.TruncatedSeries.conv p y (d + i) ≡ 0𝔽
      first i lt = trans (realise (suc d) f (degree c) y _) (zeros-before c _ (N.m≤m+n d i) (N.≤-trans (N.+-monoʳ-< d lt) enough))

    fits : ∀ {m d b f} (c : Connection m d f) → d + b ≡ suc m → pair f y m ≢ 0𝔽 → b ≤ s
    fits {m} {d} {b} c eq active = N.≮⇒≥ (λ lt → active (stable c (s≤s⁻¹ (N.≤-trans (N.+-monoʳ-< d lt) (N.≤-reflexive eq)))
      m (N.m+n≤o⇒m≤o d (s≤s⁻¹ (N.≤-trans (N.+-monoʳ-< d lt) (N.≤-reflexive eq))))))


  solve : ∀ t → s ≤ t → ∀ count → Answer t count (S.locator t (sample y 0 count))
  solve t cap count = Core.solve t cap count (λ _ c eq active → fits c eq active)

-- A known recurrence is only required on the prefix being processed.
module Finite (t end : ℕ) (y p : Stream) (degree : Beyond (suc t) p) (norm : p 0 ≡ 1𝔽)
              (zeros : ∀ j → t ≤ j → j < end → pair p y j ≡ 0𝔽) where
  module Core = General t y
  open Core public hiding (solve)

  fit : Core.Fit end
  fit {m} {d} {b} {f} m<end c balance active =
    finite-fit d b t m end f p y (Connection.degree c) degree norm (Connection.zeros-before c) zeros m<end balance active

  solve : Answer t end (S.locator t (sample y 0 end))
  solve = Core.solve t N.≤-refl end fit

  locator-normalized : head (S.locator t (sample y 0 end)) ≡ 1𝔽
  locator-normalized with solve
  ... | solution d f c eq = trans (cong head eq) (Connection.norm c)

  -- The executable padded register satisfies every required recurrence row.
  locator-recurrence : ∀ j → t ≤ j → j < end →
    HQC.TruncatedSeries.conv (S.locator t (sample y 0 end)) y j ≡ 0𝔽
  locator-recurrence j lo hi with solve
  ... | solution d f c eq = trans (cong (λ v → HQC.TruncatedSeries.conv v y j) eq)
    (trans (realise (suc t) f bounded y j)
      (Connection.zeros-before c j (N.≤-trans (Connection.small c) lo) hi))
    where
    bounded : Beyond (suc t) f
    bounded i le = Connection.degree c i (N.≤-trans (s≤s (Connection.small c)) le)
