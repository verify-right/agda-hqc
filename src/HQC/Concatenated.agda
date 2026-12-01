{-# OPTIONS --safe --without-K #-}
module HQC.Concatenated where

open import HQC.Byte using (Byte; 1𝔽)
import HQC.ReedSolomon as RS
import HQC.SyndromeDecoder as Decoder
import HQC.ReedMuller as RM
import HQC.Radius as Radius
import HQC.PKE as PKE
import Coding.Binary
open import Data.Bool.Base using (Bool; false; true; not; _xor_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _<_)
open import Data.Fin.Base as F using (Fin)
open import Data.Product.Base using (_×_; _,_)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup; tabulate)
import Data.Vec.Properties as VP
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_; _≗_; cong; cong₂; refl; trans)

-- A byte polynomial uses low-degree bits first. The affine slope visits
-- the most significant coordinate first, and the high bit is the constant.
symbol : Byte → RM.Symbol 7
symbol (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []) = (g ∷ f ∷ e ∷ d ∷ c ∷ b ∷ a ∷ []) , h

pack : RM.Symbol 7 → Byte
pack (g ∷ f ∷ e ∷ d ∷ c ∷ b ∷ a ∷ [] , h) = a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []

pack-symbol : ∀ b → pack (symbol b) ≡ b
pack-symbol (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []) = refl

gather : ∀ {A : Set} d → (Vec Bool d → A) → RM.Cube A d
gather zero f = RM.leaf (f [])
gather (suc d) f = RM.fork (gather d (λ s → f (false ∷ s))) (gather d (λ s → f (true ∷ s)))

gather-cong : ∀ {A : Set} d (f g : Vec Bool d → A) → f ≗ g → gather d f ≡ gather d g
gather-cong zero f g eq = cong RM.leaf (eq [])
gather-cong (suc d) f g eq = cong₂ RM.fork
  (gather-cong d _ _ (λ s → eq (false ∷ s))) (gather-cong d _ _ (λ s → eq (true ∷ s)))

value : ∀ {d} → RM.Symbol d → Vec Bool d → Bool
value ([] , c) [] = c
value (h ∷ s , c) (false ∷ x) = value (s , c) x
value (h ∷ s , c) (true  ∷ x) = value (s , RM.phase h c) x

ones : ∀ {d r} → RM.Block d r → ℕ
ones (RM.leaf xs) = RM.errors xs false
ones (RM.fork l r) = ones l + ones r

private
  xor-miss : ∀ c e → RM.miss (c xor e) c ≡ RM.miss e false
  xor-miss false false = refl
  xor-miss false true  = refl
  xor-miss true  false = refl
  xor-miss true  true  = refl

  leaf-weight : ∀ r c (e : Fin r → Bool) →
    RM.errors (tabulate (λ j → c xor e j)) c ≡ RM.errors (tabulate e) false
  leaf-weight zero c e = refl
  leaf-weight (suc r) c e = cong₂ _+_ (xor-miss c (e F.zero)) (leaf-weight r c (λ j → e (F.suc j)))

masked-distance : ∀ {d r} (m : RM.Symbol d) (e : Vec Bool d → Fin r → Bool) →
  RM.distance (gather d (λ s → tabulate (λ j → value m s xor e s j))) m ≡
  ones (gather d (λ s → tabulate (e s)))
masked-distance {r = r} ([] , c) e = leaf-weight r c (e [])
masked-distance (h ∷ s , c) e = cong₂ _+_
  (masked-distance (s , c) (λ x → e (false ∷ x)))
  (masked-distance (s , RM.phase h c) (λ x → e (true ∷ x)))

-- Within each byte, logical coordinate 0 is the most significant wire bit.
-- Higher bits choose the byte unchanged. The C reference uses bit ^ 7.
binaryIndex : ∀ {d} → Vec Bool d → Fin (Radius.size d 1)
binaryIndex [] = F.zero
binaryIndex {suc d} (false ∷ xs) = binaryIndex xs F.↑ˡ Radius.size d 1
binaryIndex {suc d} (true  ∷ xs) = Radius.size d 1 F.↑ʳ binaryIndex xs

wireBit : Vec Bool 7 → Fin 128
wireBit (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ []) =
  binaryIndex (a ∷ b ∷ c ∷ d ∷ not e ∷ not f ∷ not g ∷ [])

module Family (d : ℕ) (toSymbol : Byte → RM.Symbol d) (fromSymbol : RM.Symbol d → Byte)
              (section : ∀ b → fromSymbol (toSymbol b) ≡ b)
              (offset : Vec Bool d → Fin (Radius.size d 1))
              (t k copies : ℕ) (g : Vec Byte (t + t))
            (roots : ∀ i → RS.eval (g V.∷ʳ 1𝔽) (lookup (Decoder.powers (t + t) HQC.Byte.α) i) ≡ HQC.Byte.0𝔽) where
  module Outer = Decoder.Code t k
  open Outer using (n)
  Index = Fin n × Fin copies × Vec Bool d
  Received = Index → Bool

  wire : Index → Fin (n * (copies * Radius.size d 1))
  wire (i , j , s) = F.combine i (F.combine j (offset s))

  render : Vec Byte n → Received
  render cw (i , j , s) = value (toSymbol (lookup cw i)) s

  encode : Vec Byte k → Received
  encode m = render (RS.encode g m)

  block : Received → Fin n → RM.Block d copies
  block w i = gather d (λ s → tabulate (λ j → w (i , j , s)))

  inner : Received → Vec Byte n
  inner w = tabulate (λ i → fromSymbol (RM.decode (block w i)))

  decode : Received → Vec Byte k
  decode w = Outer.decode (inner w)

  block-cong : ∀ w v (eq : w ≗ v) i → block w i ≡ block v i
  block-cong w v eq i = gather-cong d
    (λ s → tabulate (λ j → w (i , j , s))) (λ s → tabulate (λ j → v (i , j , s)))
    (λ s → VP.tabulate-cong {f = λ j → w (i , j , s)} {g = λ j → v (i , j , s)} (λ j → eq (i , j , s)))

  decode-cong : ∀ w v → w ≗ v → decode w ≡ decode v
  decode-cong w v eq = cong Outer.decode (VP.tabulate-cong
    {f = λ i → fromSymbol (RM.decode (block w i))} {g = λ i → fromSymbol (RM.decode (block v i))}
    (λ i → cong (λ b → fromSymbol (RM.decode b)) (block-cong w v eq i)))

  Good : Vec Byte k → Received → Set
  Good m w = ∀ i → let errors = RM.distance (block w i) (toSymbol (lookup (RS.encode g m) i))
                    in errors + errors < Radius.gap d copies

  private
    inner-correct : ∀ m w → (∀ i → RM.decode (block w i) ≡ toSymbol (lookup (RS.encode g m) i)) →
                    decode w ≡ m
    inner-correct m w each = trans (cong Outer.decode (trans
      (VP.tabulate-cong {f = λ i → fromSymbol (RM.decode (block w i))} {g = lookup (RS.encode g m)}
        (λ i → trans (cong fromSymbol (each i)) (section (lookup (RS.encode g m) i))))
      (VP.tabulate∘lookup (RS.encode g m)))) (Outer.roundtrip g roots m)

  recover : ∀ m w → Good m w → decode w ≡ m
  recover m w good = inner-correct m w (λ i → Radius.correct (block w i)
    (toSymbol (lookup (RS.encode g m) i)) (good i))

  StrictWinner : Vec Byte k → Received → Set
  StrictWinner m w = ∀ i a → let intended = toSymbol (lookup (RS.encode g m) i)
                             in a ≢ intended → RM.distance (block w i) intended < RM.distance (block w i) a

  recover-strict : ∀ m w → StrictWinner m w → decode w ≡ m
  recover-strict m w wins = inner-correct m w (λ i → Radius.unique-nearest (block w i)
    (toSymbol (lookup (RS.encode g m) i)) (wins i))

  module Ring (predN : ℕ) (embed : Fin (n * (copies * Radius.size d 1)) → Fin (suc predN)) where
    module P = PKE.Core predN (λ u → embed (wire u))
    module C = P.Codec encode decode decode-cong

    InRadius : Received → Set
    InRadius e = ∀ i → let w = ones (block e i) in w + w < Radius.gap d copies

    decrypt-bounded : ∀ h x y m r₁ r₂ e → InRadius (P.noise x y r₁ r₂ e) →
      decode (P.unmask y (P.encryptWord h (P.publicPart h x y) (encode m) r₁ r₂ e)) ≡ m
    decrypt-bounded h x y m r₁ r₂ e bound = C.decrypt-correct h x y m r₁ r₂ e m
      (recover m (encode m P.⊕ᵢ err) good)
      where
      err = P.noise x y r₁ r₂ e
      good : Good m (encode m P.⊕ᵢ err)
      good i = E.subst (λ z → z + z < Radius.gap d copies)
        (E.sym (masked-distance (toSymbol (lookup (RS.encode g m) i)) (λ s j → err (i , j , s)))) (bound i)

    decrypt-strict : ∀ h x y m r₁ r₂ e → StrictWinner m (encode m P.⊕ᵢ P.noise x y r₁ r₂ e) →
      decode (P.unmask y (P.encryptWord h (P.publicPart h x y) (encode m) r₁ r₂ e)) ≡ m
    decrypt-strict h x y m r₁ r₂ e wins = C.decrypt-correct h x y m r₁ r₂ e m
      (recover-strict m (encode m P.⊕ᵢ P.noise x y r₁ r₂ e) wins)

    module Trials {trials : ℕ} (weight : Fin trials → ℕ)
      (h x y : Fin trials → Coding.Binary.Word (suc predN)) (m : Fin trials → Vec Byte k)
      (r₁ r₂ e : Fin trials → Coding.Binary.Word (suc predN)) where

      open import HQC.Failure using (mass; mass-mono)
      open import Data.Nat.Base using (_≤_)
      import Data.Nat.Properties as N
      import Data.Fin.Properties as FP
      open import Relation.Nullary.Decidable using (Dec; does; yes; no)
      open import Data.Empty using (⊥-elim)

      received : Fin trials → Vec Byte k
      received i = decode (P.unmask (y i) (P.encryptWord (h i) (P.publicPart (h i) (x i) (y i))
                     (encode (m i)) (r₁ i) (r₂ i) (e i)))

      private
        in-radius? : ∀ i → Dec (InRadius (P.noise (x i) (y i) (r₁ i) (r₂ i) (e i)))
        in-radius? i = FP.all? λ j → let count = ones (block (P.noise (x i) (y i) (r₁ i) (r₂ i) (e i)) j)
                                     in (count + count) N.<? Radius.gap d copies

      failed outside : Fin trials → Bool
      failed i = not (does (VP.≡-dec HQC.Byte._≟_ (received i) (m i)))
      outside i = not (does (in-radius? i))

      failure-mass : mass weight failed ≤ mass weight outside
      failure-mass = mass-mono weight failed outside covered
        where
        covered : ∀ i → outside i ≡ false → failed i ≡ false
        covered i with in-radius? i
        ... | no _ = λ ()
        ... | yes bound with VP.≡-dec HQC.Byte._≟_ (received i) (m i)
        ...   | yes _ = λ _ → refl
        ...   | no neq = ⊥-elim (neq (decrypt-bounded (h i) (x i) (y i) (m i) (r₁ i) (r₂ i) (e i) bound))

module Code = Family 7 symbol pack pack-symbol wireBit
