{-# OPTIONS --safe --without-K #-}
-- The executable wire layout of `HQC.Implementation.Wire` is the layout of
-- `Concatenated.Family.wire` with offset `Concatenated.wireBit` (the
-- layout of `Concatenated.Code`): coordinate (i, j, s) is bit
--   position (i , j , s) = combine i (combine j (wireBit s))
--                        = (copies·128)·i + 128·j + wireBit s.
-- * `toWire-spec`: bit `position x` of `toWire w` is w x; `toWire w` has
--   n₁·copies·128 bits (`length-toWire`).
-- * `fromWire-spec`: `fromWire bs x` is bit `position x` of bs (false
--   beyond the end), so `fromWire (toWire w)` is w (`fromWire-toWire`).
-- `path-wireBit` (path inverts wireBit) is checked by evaluation on all
-- 128 offsets (`every-sound`).
module HQC.ImplementationWire where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _<_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Fin.Base using (Fin; toℕ; combine)
import Data.Fin.Base as F
open import Data.Fin.Properties using (toℕ-combine; toℕ<n)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup; allFin)
open import Data.Vec.Properties using (lookup-map; lookup-allFin)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import HQC.Implementation using (Seq; Bits; []; _∷_; _++_; drop; pad; fromVec; concatMap; chunk; sameBits; sameBits-sound; module Wire)
open import HQC.SeqProperties using (at; length; at-++ˡ; at-++ʳ; length-++; at-drop)
open import HQC.Concatenated using (wireBit)

------------------------------------------------------------------------
-- Finite checks over bit vectors.

every : ∀ m → (Vec Bool m → Bool) → Bool
every zero p = p []
every (suc m) p = every m (λ s → p (false ∷ s)) ∧ every m (λ s → p (true ∷ s))

every-sound : ∀ m p → every m p ≡ true → ∀ s → p s ≡ true
every-sound zero p e [] = e
every-sound (suc m) p e (b ∷ s) with every m (λ s → p (false ∷ s)) in e₀ | b
... | true | false = every-sound m (λ s → p (false ∷ s)) e₀ s
... | true | true = every-sound m (λ s → p (true ∷ s)) e s

------------------------------------------------------------------------
-- Sequences of vectors and of equal-length blocks.

at-fromVec : ∀ {m} (v : Vec Bool m) (q : Fin m) → at (fromVec v) (toℕ q) ≡ lookup v q
at-fromVec (x ∷ v) F.zero = refl
at-fromVec (x ∷ v) (F.suc q) = at-fromVec v q

length-fromVec : ∀ {A : Set} {m} (v : Vec A m) → length (fromVec v) ≡ m
length-fromVec [] = refl
length-fromVec (x ∷ v) = cong suc (length-fromVec v)

lookup-pad : ∀ {m} xs (q : Fin m) → lookup (pad m false xs) q ≡ at xs (toℕ q)
lookup-pad [] F.zero = refl
lookup-pad [] (F.suc q) = lookup-pad [] q
lookup-pad (x ∷ xs) F.zero = refl
lookup-pad (x ∷ xs) (F.suc q) = lookup-pad xs q

drop-drop : ∀ {X : Set} a b (xs : Seq X) → drop a (drop b xs) ≡ drop (b + a) xs
drop-drop a zero xs = refl
drop-drop a (suc b) [] with a
... | zero = refl
... | suc a = refl
drop-drop a (suc b) (x ∷ xs) = drop-drop a b xs

module Blocks {A : Set} (L : ℕ) (f : A → Bits) (len : ∀ a → length (f a) ≡ L) where

  -- Bit L·p + q of the concatenation is bit q of block p.
  at-concat : ∀ {m} (xs : Vec A m) (p : Fin m) (q : Fin L) →
    at (concatMap f (fromVec xs)) (toℕ (combine p q)) ≡ at (f (lookup xs p)) (toℕ q)
  at-concat xs p q = trans (cong (at (concatMap f (fromVec xs))) (toℕ-combine p q)) (go xs p)
    where
    go : ∀ {m} (xs : Vec A m) (p : Fin m) → at (concatMap f (fromVec xs)) (L * toℕ p + toℕ q) ≡ at (f (lookup xs p)) (toℕ q)
    go (x ∷ xs) F.zero = trans (cong (λ i → at (concatMap f (fromVec (x ∷ xs))) (i + toℕ q)) (NP.*-zeroʳ L))
                                (at-++ˡ (f x) (concatMap f (fromVec xs)) (toℕ q) (subst (toℕ q <_) (sym (len x)) (toℕ<n q)))
    go (x ∷ xs) (F.suc p) = trans
      (cong (at (concatMap f (fromVec (x ∷ xs))))
            (trans (cong (_+ toℕ q) (NP.*-suc L (toℕ p)))
                   (trans (NP.+-assoc L (L * toℕ p) (toℕ q)) (cong (_+ (L * toℕ p + toℕ q)) (sym (len x))))))
      (trans (at-++ʳ (f x) (concatMap f (fromVec xs)) (L * toℕ p + toℕ q)) (go xs p))

  length-concat : ∀ {m} (xs : Vec A m) → length (concatMap f (fromVec xs)) ≡ m * L
  length-concat [] = refl
  length-concat (x ∷ xs) = trans (length-++ (f x) (concatMap f (fromVec xs))) (cong₂ _+_ (len x) (length-concat xs))

module Chunks {X A : Set} (L : ℕ) (g : Seq X → A × Seq X) (rest : ∀ xs → proj₂ (g xs) ≡ drop L xs) where
  chunk-rest : ∀ m xs → proj₂ (chunk m g xs) ≡ drop (m * L) xs
  chunk-rest zero xs = refl
  chunk-rest (suc m) xs with g xs | rest xs
  ... | a , r | refl with chunk m g r | chunk-rest m r
  ...   | as , r′ | e = trans e (drop-drop (m * L) L xs)

  chunk-lookup : ∀ m xs (p : Fin m) → lookup (proj₁ (chunk m g xs)) p ≡ proj₁ (g (drop (L * toℕ p) xs))
  chunk-lookup (suc m) xs p with g xs in eg | rest xs
  ... | a , r | refl with chunk m g r | chunk-lookup m r
  ...   | as , r′ | ih with p
  ...     | F.zero = trans (cong proj₁ (sym eg)) (cong (λ i → proj₁ (g (drop i xs))) (sym (NP.*-zeroʳ L)))
  ...     | F.suc p′ = trans (ih p′)
      (cong (λ ys → proj₁ (g ys)) (trans (drop-drop (L * toℕ p′) L xs) (cong (λ i → drop i xs) (sym (NP.*-suc L (toℕ p′))))))

------------------------------------------------------------------------
-- The layout.

module Layout (n₁ copies : ℕ) where
  open Wire n₁ copies

  position : Fin n₁ × Fin copies × Vec Bool 7 → Fin (n₁ * (copies * 128))
  position (i , j , s) = combine i (combine j (wireBit s))

  path-wireBit : ∀ s → path (toℕ (wireBit s)) ≡ s
  path-wireBit s = sameBits-sound _ _ (every-sound 7 (λ s → sameBits (path (toℕ (wireBit s))) s) refl s)

  lookup-paths : ∀ s → lookup paths (wireBit s) ≡ s
  lookup-paths s = trans (lookup-map (wireBit s) (λ i → path (toℕ i)) (allFin 128))
                         (trans (cong (λ i → path (toℕ i)) (lookup-allFin (wireBit s))) (path-wireBit s))

  private
    module Inner (w : Fin n₁ × Fin copies × Vec Bool 7 → Bool) (i : Fin n₁) =
      Blocks 128 (λ j → fromVec (V.map (λ s → w (i , j , s)) paths)) (λ j → length-fromVec (V.map (λ s → w (i , j , s)) paths))
    module Outer (w : Fin n₁ × Fin copies × Vec Bool 7 → Bool) =
      Blocks (copies * 128) (λ i → concatMap (λ j → fromVec (V.map (λ s → w (i , j , s)) paths)) (fromVec (allFin copies)))
             (λ i → Inner.length-concat w i (allFin copies))

  length-toWire : ∀ w → length (toWire w) ≡ n₁ * (copies * 128)
  length-toWire w = Outer.length-concat w (allFin n₁)

  toWire-spec : ∀ w x → at (toWire w) (toℕ (position x)) ≡ w x
  toWire-spec w (i , j , s) =
    trans (Outer.at-concat w (allFin n₁) i (combine j (wireBit s)))
    (trans (cong (λ i′ → at (concatMap (λ j → fromVec (V.map (λ s → w (i′ , j , s)) paths)) (fromVec (allFin copies))) _) (lookup-allFin i))
    (trans (Inner.at-concat w i (allFin copies) j (wireBit s))
    (trans (cong (λ j′ → at (fromVec (V.map (λ s → w (i , j′ , s)) paths)) (toℕ (wireBit s))) (lookup-allFin j))
    (trans (at-fromVec (V.map (λ s → w (i , j , s)) paths) (wireBit s))
    (trans (lookup-map (wireBit s) (λ s → w (i , j , s)) paths)
           (cong (λ s′ → w (i , j , s′)) (lookup-paths s)))))))

  private
    g : Bits → Vec Bool 128 × Bits
    g xs = pad 128 false xs , drop 128 xs
    module Rows = Chunks 128 g (λ _ → refl)
    G = chunk copies g
    module Blocks′ = Chunks (copies * 128) G (Rows.chunk-rest copies)

  fromWire-spec : ∀ bs x → fromWire bs x ≡ at bs (toℕ (position x))
  fromWire-spec bs (i , j , s) =
    trans (cong (λ b → lookup (lookup b j) (wireBit s)) (Blocks′.chunk-lookup n₁ bs i))
    (trans (cong (λ r → lookup r (wireBit s)) (Rows.chunk-lookup copies (drop (copies * 128 * toℕ i) bs) j))
    (trans (lookup-pad (drop (128 * toℕ j) (drop (copies * 128 * toℕ i) bs)) (wireBit s))
    (trans (at-drop (128 * toℕ j) _ (toℕ (wireBit s)))
    (trans (at-drop (copies * 128 * toℕ i) bs _)
           (cong (at bs) (sym (trans (toℕ-combine i _) (cong (copies * 128 * toℕ i +_) (toℕ-combine j (wireBit s))))))))))

  fromWire-toWire : ∀ w x → fromWire (toWire w) x ≡ w x
  fromWire-toWire w x = trans (fromWire-spec (toWire w) x) (toWire-spec w x)
