{-# OPTIONS --safe --without-K #-}
-- Compare nearest candidates by the residual at 0 and the unit vectors
-- (in coordinate order), using the first copy at each point. Two affine
-- functions agreeing on these d+1 points are equal. Their earliest
-- differing truth-table coordinate is always among these points.
module HQC.ReedMullerCanonical where

open import Data.Bool.Base using (Bool; false; true; _xor_)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _≤_)
import Data.Nat.Properties as N
import Data.Product.Relation.Binary.Lex.NonStrict as Lex
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Base as V using ([]; _∷_)
open import Data.List.Base using (tabulate)
open import Data.List.Membership.Propositional using (lose)
open import Data.List.Membership.Propositional.Properties using (∈-tabulate⁺)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; subst; subst₂; sym; trans)
import HQC.ReedMuller as RM
open RM using (Block; Symbol; leaf; fork; phase)
open import HQC.MaximumLikelihood using (complete; symbols)
private
  order = Lex.×-totalOrder N.≤-decTotalOrder N.≤-totalOrder
  open import Data.List.Extrema order
  open import Relation.Binary.Bundles using (TotalOrder)

bit : Bool → ℕ
bit false = 0
bit true = 1

first : ∀ {d r} → Block d (suc r) → Bool
first (leaf (a ∷ _)) = a
first (fork l _) = first l

-- Gather the received bits once. The head at a fork is the sample
-- at the unit vector for the most significant slope coordinate.
samples : ∀ {d r} → Block d (suc r) → V.Vec Bool (suc d)
samples (leaf (a ∷ _)) = a ∷ []
samples (fork l r) = first r ∷ samples l

-- Append a less significant residual bit to the natural-number key.
extend : ℕ → Bool → ℕ
extend k false = 2 * k
extend k true = suc (2 * k)

rank : ∀ {d} → V.Vec Bool (suc d) → Symbol d → ℕ
rank {0} (a ∷ []) ([] , c) = bit (a xor c)
rank {suc d} (a ∷ rest) (h ∷ s , c) =
  extend (rank rest (s , c)) (a xor phase h c)

module Decision {d r} (w : Block d (suc r)) where
  private
    table = RM.spectrum w
    bits = samples w
    key = λ m → RM.score table m , rank bits m
    labels = tabulate (symbols d)

  decode : Symbol d
  decode = argmin key (V.replicate d false , false) labels

  order-key : Symbol d → _
  order-key = key

  minimal : ∀ m → TotalOrder._≤_ order (key decode) (key m)
  minimal m with complete d m
  ... | i , refl = f[argmin]≤v⁺ {f = key} _ labels
    (inj₂ (lose (∈-tabulate⁺ {f = symbols d} i) (TotalOrder.refl order)))

  nearest : ∀ m → RM.distance w decode ≤ RM.distance w m
  nearest m = subst₂ _≤_ (RM.spectrum-distance w decode) (RM.spectrum-distance w m) (lower (minimal m))
    where
    lower : ∀ {a b} → TotalOrder._≤_ order a b → proj₁ a ≤ proj₁ b
    lower (inj₁ (lt , _)) = lt
    lower (inj₂ (eq , _)) = N.≤-reflexive eq

  agrees-when-unique : (∀ m → RM.distance w m ≡ RM.distance w (RM.decode w) → m ≡ RM.decode w) →
    decode ≡ RM.decode w
  agrees-when-unique unique = unique decode (N.≤-antisym (nearest (RM.decode w)) (RM.nearest w decode))

module Example where
  tied : Block 0 2
  tied = leaf (true ∷ false ∷ [])

  canonical : Decision.decode tied ≡ ([] , true)
  canonical = refl

  current : RM.decode tied ≡ ([] , false)
  current = refl

private
  open import Data.Bool.Properties using (xor-assoc; xor-comm)
  open import Data.Empty using (⊥-elim)
  open import Data.Product.Base using (_×_)
  open import HQC.TieFairness using (_⊞_; _⊕ˢ_; shift; ⊕-cancel; phase-xor)

  extend-injective : ∀ k j a b → extend k a ≡ extend j b → k ≡ j × a ≡ b
  extend-injective k j false false eq = N.*-cancelˡ-≡ k j 2 eq , refl
  extend-injective k j true true eq = N.*-cancelˡ-≡ k j 2 (N.suc-injective eq) , refl
  extend-injective k j false true eq = ⊥-elim (N.even≢odd k j eq)
  extend-injective k j true false eq = ⊥-elim (N.even≢odd j k (sym eq))

  bit-injective : ∀ a b → bit a ≡ bit b → a ≡ b
  bit-injective false false _ = refl
  bit-injective true true _ = refl

  cancel-bit : ∀ b a c → b xor a ≡ b xor c → a ≡ c
  cancel-bit false a c eq = eq
  cancel-bit true false false eq = refl
  cancel-bit true true true eq = refl

  slope : ∀ c a b → phase a c ≡ phase b c → a ≡ b
  slope false false false _ = refl
  slope false true true _ = refl
  slope true false false _ = refl
  slope true true true _ = refl

  rank-injective : ∀ {d} bits (a b : Symbol d) → rank bits a ≡ rank bits b → a ≡ b
  rank-injective (x ∷ []) ([] , a) ([] , b) eq = cong ([] ,_) (cancel-bit x a b (bit-injective _ _ eq))
  rank-injective (x ∷ xs) (h ∷ u , a) (k ∷ v , b) eq with
    extend-injective (rank xs (u , a)) (rank xs (v , b)) (x xor phase h a) (x xor phase k b) eq
  ... | prefix , last with rank-injective xs (u , a) (v , b) prefix
  ...   | refl = cong (λ j → j ∷ u , a) (slope a h k (cancel-bit x (phase h a) (phase k a) last))

  first-shift : ∀ {d r} (w : Block d (suc r)) s c →
    first (w ⊞ RM.encode (suc r) (s , c)) ≡ first w xor c
  first-shift (leaf (a ∷ _)) [] c = refl
  first-shift (fork l _) (h ∷ s) c = first-shift l s c

  -- Linearity of affine evaluation and associativity of XOR at a sample.
  sample-shift : ∀ x h c k b → (x xor phase h c) xor phase k b ≡ x xor phase (k xor h) (b xor c)
  sample-shift x h c k b = trans (xor-assoc x (phase h c) (phase k b))
    (cong (x xor_) (trans (xor-comm (phase h c) (phase k b)) (phase-xor k h b c)))

  rank-shift : ∀ {d r} (w : Block d (suc r)) x a →
    rank (samples (w ⊞ RM.encode (suc r) x)) a ≡ rank (samples w) (a ⊕ˢ x)
  rank-shift (leaf (z ∷ _)) ([] , c) ([] , b) = cong bit (sample-shift z false c false b)
  rank-shift (fork l r) (h ∷ s , c) (k ∷ u , b) = cong₂ extend (rank-shift l (s , c) (u , b))
    (trans (cong (_xor phase k b) (first-shift r s (phase h c))) (sample-shift (first r) h c k b))

module Translation {d r} (e : Block d (suc r)) (x : Symbol d) where
  private
    y = e ⊞ RM.encode (suc r) x
    module E = Decision e
    module Y = Decision y

    shift-key : ∀ a → Y.order-key a ≡ E.order-key (a ⊕ˢ x)
    shift-key a = cong₂ _,_ (trans (RM.spectrum-distance y a) (trans (shift e x a) (sym (RM.spectrum-distance e (a ⊕ˢ x)))))
      (rank-shift e x a)

    low : TotalOrder._≤_ order (E.order-key (Y.decode ⊕ˢ x)) (E.order-key E.decode)
    low = subst₂ (TotalOrder._≤_ order) (shift-key Y.decode)
      (trans (shift-key (E.decode ⊕ˢ x)) (cong E.order-key (⊕-cancel E.decode x))) (Y.minimal _)

  equivariant : Y.decode ≡ E.decode ⊕ˢ x
  equivariant = trans (sym (⊕-cancel Y.decode x)) (cong (_⊕ˢ x)
    (rank-injective (samples e) _ _ (proj₂ (TotalOrder.antisym order low (E.minimal _)))))

-- The tree visits the left half, then the right half. Within a leaf it
-- visits all copies in vector order. This compares the full residuals.
module ResidualOrder where
  open import Data.Nat.Base using (_<_; s≤s)
  open import Data.Empty using (⊥)
  open import Data.Sum.Base using (_⊎_)
  open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
  open import Data.Vec.Relation.Binary.Lex.Core {A = Bool} using () renaming (Lex to VectorOrder; this to first-difference)

  Before : ∀ {d r} → Block d r → Block d r → Set
  Before (leaf xs) (leaf ys) = VectorOrder ⊥ _≡_ (λ a b → bit a < bit b) xs ys
  Before (fork l r) (fork u v) = Before l u ⊎ (l ≡ u × Before r v)

  residual : ∀ {d r} (w : Block d r) → Symbol d → Block d r
  residual {r = r} w a = w ⊞ RM.encode r a

  private
    at-first : ∀ {d r} (u v : Block d (suc r)) → bit (first u) < bit (first v) → Before u v
    at-first (leaf (_ ∷ _)) (leaf (_ ∷ _)) h = first-difference h refl
    at-first (fork l _) (fork u _) h = inj₁ (at-first l u h)

    low : ∀ k b → 2 * k ≤ extend k b
    low k false = N.≤-refl
    low k true = N.n≤1+n _

    high : ∀ k b → extend k b < 2 * suc k
    high k false = subst (extend k false <_) (sym (N.*-suc 2 k)) (N.n≤1+n _)
    high k true = subst (extend k true <_) (sym (N.*-suc 2 k)) N.≤-refl

    last-bit : ∀ k a b → extend k a < extend k b → bit a < bit b
    last-bit k false true _ = N.≤-refl
    last-bit k false false p = ⊥-elim (N.<-irrefl refl p)
    last-bit k true true p = ⊥-elim (N.<-irrefl refl p)
    last-bit k true false p = ⊥-elim (N.<⇒≱ p (low k true))

    digits : ∀ k j a b → extend k a < extend j b → (k < j) ⊎ (k ≡ j × bit a < bit b)
    digits k j a b p with N.<-cmp k j
    ... | tri< h _ _ = inj₁ h
    ... | tri≈ _ refl _ = inj₂ (refl , last-bit k a b p)
    ... | tri> _ _ h = ⊥-elim (N.<⇒≱ p (N.<⇒≤ (N.<-≤-trans (high j b)
      (N.≤-trans (N.*-monoʳ-≤ 2 h) (low k a)))))

  rank-before : ∀ {d r} (w : Block d (suc r)) a b →
    rank (samples w) a < rank (samples w) b → Before (residual w a) (residual w b)
  rank-before (leaf (x ∷ xs)) ([] , a) ([] , b) lt = first-difference lt refl
  rank-before (fork l r) (h ∷ u , a) (k ∷ v , b) lt with
    digits (rank (samples l) (u , a)) (rank (samples l) (v , b)) (first r xor phase h a) (first r xor phase k b) lt
  ... | inj₁ prefix = inj₁ (rank-before l (u , a) (v , b) prefix)
  ... | inj₂ (eq , last) with rank-injective (samples l) (u , a) (v , b) eq
  ...   | refl = inj₂ (refl , at-first (residual r (u , phase h a)) (residual r (u , phase k a))
    (subst₂ _<_ (sym (cong bit (first-shift r u (phase h a)))) (sym (cong bit (first-shift r u (phase k a)))) last))

  -- Every equal-distance competitor has the same label or a later
  -- residual in full coordinate order.
  least-on-ties : ∀ {d r} (w : Block d (suc r)) b → let a = Decision.decode w in
    RM.distance w a ≡ RM.distance w b → a ≡ b ⊎ Before (residual w a) (residual w b)
  least-on-ties w b same with Decision.minimal w b
  ... | inj₁ (_ , ne) = ⊥-elim (ne (trans (RM.spectrum-distance w (Decision.decode w)) (trans same (sym (RM.spectrum-distance w b)))))
  ... | inj₂ (_ , le) with N.<-cmp (rank (samples w) (Decision.decode w)) (rank (samples w) b)
  ...   | tri< h _ _ = inj₂ (rank-before w _ b h)
  ...   | tri≈ _ eq _ = inj₁ (rank-injective (samples w) _ b eq)
  ...   | tri> _ _ gt = ⊥-elim (N.≤⇒≯ le gt)
