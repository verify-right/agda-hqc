{-# OPTIONS --safe --without-K #-}
module HQC.OuterGuarantees where

open import HQC.Byte
open import HQC.Field using (Distinct; ring)
open import HQC.SymbolDistance using (miss; distance)
import HQC.SymbolDistance as D
import HQC.SyndromeDecoder as S
import HQC.LocatedDecoder as Located
import HQC.ReedSolomon as RS
open RS using (_⊞_)
import HQC.Concatenated as C
import Coding.Binary
import HQC.Radius as Radius
import HQC.ReedMuller as RM
import HQC.SaltedKEM as KEM
import Data.Fin.Properties as FP
import Data.Bool.Properties as B
open import HQC.Failure using (mass; mass-mono; failure-bound; module Symbols)
import HQC.MaximumLikelihood
import Probability.Counting as Count
open import Probability.Counting using (sum)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as N
open import HQC.Failure using (module FB; ofℕ-count)
import Probability.FactorialMoments N.+-*-commutativeSemiring as FM
open import Probability.FixedWeight using (choose)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup)
import Data.Vec.Properties as VP
open import Data.Bool.Base using (true; false; not)
open import Data.Fin.Base as F using (Fin)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (Dec; yes; no; does; dec-true; _×?_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; _≗_; refl; trans; cong; cong₂; sym)

private
  holds : ∀ {A : Set} (d : Dec A) → not (does d) ≡ false → A
  holds (yes a) _ = a
  holds (no _) ()

module Family (d : ℕ) (toSymbol : Byte → RM.Symbol d) (fromSymbol : RM.Symbol d → Byte)
              (section : ∀ b → fromSymbol (toSymbol b) ≡ b)
              (offset : Vec Data.Bool.Base.Bool d → Fin (Radius.size d 1)) (l k copies : ℕ) where
  t = suc l
  open S.Code t k using (n; roots; roundtrip) renaming (decode to outer)
  xs = S.powers n 1𝔽
  module WithCode (g : Vec Byte (t + t)) (root : ∀ j → RS.eval (g V.∷ʳ 1𝔽) (lookup roots j) ≡ 0𝔽)
                  (ds : Distinct xs) (nz : ∀ i → lookup xs i ≢ 0𝔽) where
    module Distance = D.Code.Geometry t k ds nz g root
    module Codec = C.Family d toSymbol fromSymbol section offset t k copies g root
    open Codec using (inner; encode; decode; wire; Received; decode-cong)

    outer-correct : ∀ w m → distance w (RS.encode g m) ≤ t → outer w ≡ m
    outer-correct = Located.Code.At.decode-radius t k ds nz g root

    one-symbol : ∀ w m → distance w (RS.encode g m) ≤ 1 → outer w ≡ m
    one-symbol w m fit = outer-correct w m (N.≤-trans fit (s≤s z≤n))

    OuterGood : Vec Byte k → Vec Byte n → Set
    OuterGood m u = distance u (RS.encode g m) ≤ t

    Good : Vec Byte k → Received → Set
    Good m w = OuterGood m (inner w)

    recover : ∀ m w → Good m w → decode w ≡ m
    recover m w = outer-correct (inner w) m

    module Ring (predN : ℕ) (embed : Fin (n * (copies * Radius.size d 1)) → Fin (suc predN)) where
      open Codec.Ring predN embed using (module P; module C)

      decrypt-outer : ∀ h x y m r₁ r₂ e → Good m (encode m P.⊕ᵢ P.noise x y r₁ r₂ e) →
        decode (P.unmask y (P.encryptWord h (P.publicPart h x y) (encode m) r₁ r₂ e)) ≡ m
      decrypt-outer h x y m r₁ r₂ e good = C.decrypt-correct h x y m r₁ r₂ e m (recover m (encode m P.⊕ᵢ P.noise x y r₁ r₂ e) good)

      symbol-errors : Vec Byte k → (x y r₁ r₂ e : Coding.Binary.Word (suc predN)) → ℕ
      symbol-errors m x y r₁ r₂ e = distance (inner (encode m P.⊕ᵢ P.noise x y r₁ r₂ e)) (RS.encode g m)

      private
        match? : ∀ (c v : P.Ciphertext) → Dec ((proj₁ c ≗ proj₁ v) × (proj₂ c ≗ proj₂ v))
        match? c v = FP.all? (λ i → proj₁ c i B.≟ proj₁ v i) ×? Relation.Nullary.Decidable.map′
          (λ h → λ { (i , j , s) → h i j s }) (λ h i j s → h (i , j , s))
          (FP.all? (λ i → FP.all? (λ j → HQC.Field.allBits? d (λ s → proj₂ c (i , j , s) B.≟ proj₂ v (i , j , s)))))

      -- The publicKey seed, rather than its expansion h, enters the key digest.
      module Seeded {Seed PublicSeed Salt Key Coins Digest : Set}
        (expand : Seed → PublicSeed × Coding.Binary.Word (suc predN) × Coding.Binary.Word (suc predN) × Vec Byte k)
        (publicWord : PublicSeed → Coding.Binary.Word (suc predN))
        (hash : (PublicSeed × Coding.Binary.Word (suc predN)) → Digest)
        (derive : Digest → Vec Byte k → Salt → Key × Coins)
        (masks : Coins → Coding.Binary.Word (suc predN) × Coding.Binary.Word (suc predN) × Coding.Binary.Word (suc predN))
        (reject : Digest → Vec Byte k → P.Ciphertext × Salt → Key) where

        private
          publicKey : Seed → PublicSeed × Coding.Binary.Word (suc predN)
          publicKey seed = let pub , x , y , σ = expand seed in pub , P.publicPart (publicWord pub) x y

          keys : Seed → (PublicSeed × Coding.Binary.Word (suc predN)) × Coding.Binary.Word (suc predN) × Vec Byte k
          keys seed = let pub , x , y , σ = expand seed in publicKey seed , y , σ

          encrypt : (PublicSeed × Coding.Binary.Word (suc predN)) → Vec Byte k → Coins → P.Ciphertext
          encrypt (pub , s) m coins = let r₁ , r₂ , e = masks coins in P.encryptWord (publicWord pub) s (encode m) r₁ r₂ e

          eq = λ c v → does (match? c v)
          same = λ c → dec-true (match? c c) ((λ _ → refl) , (λ _ → refl))

        module T = KEM.Transform keys hash derive reject encrypt (λ y c → decode (P.unmask y c)) eq same
        open T public using (encaps; decaps)

        honest-seeded : ∀ seed m salt →
          let pub , x , y , σ = expand seed
              pk = publicKey seed
              r₁ , r₂ , e = masks (proj₂ (derive (hash pk) m salt))
              key , ct = encaps pk m salt
          in Good m (encode m P.⊕ᵢ P.noise x y r₁ r₂ e) → decaps seed ct ≡ key
        honest-seeded seed m salt good =
          let pub , x , y , σ = expand seed
              r₁ , r₂ , e = masks (proj₂ (derive (hash (publicKey seed)) m salt))
          in T.honest seed m salt (decrypt-outer (publicWord pub) x y m r₁ r₂ e good)

        module Trials {z : ℕ} (weight : Fin z → ℕ) (seed : Fin z → Seed)
          (message : Fin z → Vec Byte k) (salt : Fin z → Salt) (equal? : (a b : Key) → Dec (a ≡ b)) where
          private
            tx = λ i → encaps (publicKey (seed i)) (message i) (salt i)
            sent = λ i → proj₁ (tx i)
            got = λ i → decaps (seed i) (proj₂ (tx i))
            equal = λ (a b : Key) → does (equal? a b)
            wrong : Fin z → ℕ
            wrong i = let pk = publicKey (seed i)
                          pub , x , y , σ = expand (seed i)
                          r₁ , r₂ , e = masks (proj₂ (derive (hash pk) (message i) (salt i)))
                      in symbol-errors (message i) x y r₁ r₂ e
          key-failed outside-radius : Fin z → Data.Bool.Base.Bool
          key-failed i = not (equal (got i) (sent i))
          outside-radius i = not (does (wrong i N.≤? t))

          key-failure-mass : mass weight key-failed ≤ mass weight outside-radius
          key-failure-mass = failure-bound equal (λ a → dec-true (equal? a a) refl) sent got weight outside-radius
            (λ i good → honest-seeded (seed i) (message i) (salt i) (holds (wrong i N.≤? t) good))

          -- (t + 1)·Pr[key ≠ sent] ≤ Σⱼ Pr[RS symbol j wrong], with no
          -- independence assumption among symbols.
          received-word : Fin z → Received
          received-word i = let pk = publicKey (seed i)
                                pub , x , y , σ = expand (seed i)
                                r₁ , r₂ , e = masks (proj₂ (derive (hash pk) (message i) (salt i)))
                            in encode (message i) P.⊕ᵢ P.noise x y r₁ r₂ e

          received : Fin z → Vec Byte n
          received i = inner (received-word i)

          key-failure-symbols : suc t * mass weight key-failed
            ≤ sum (λ j → mass weight (λ i → Symbols.wrong _≟_ (lookup (received i) j) (lookup (RS.encode g (message i)) j)))
          key-failure-symbols = Symbols.decoder-markov _≟_ equal (λ a → dec-true (equal? a a) refl) sent got weight
            received (λ i → RS.encode g (message i)) t (λ i ok → honest-seeded (seed i) (message i) (salt i) ok)

          -- Each RS symbol is the image of an RM block decoding. A wrong
          -- symbol needs a wrong block, and a wrong block needs a competing
          -- RM codeword at least as close (agda-coding-theory). So
          --   (t + 1)·Pr[key ≠ sent] ≤ Σⱼ Σₐ Pr[competitor a of block j is at least as close],
          -- for any distribution of seeds, messages and salts.
          intended : Fin z → Fin n → RM.Symbol d
          intended i j = toSymbol (lookup (RS.encode g (message i)) j)

          private
            module ML = HQC.MaximumLikelihood.Failure N.+-*-commutativeSemiring Count.ordered d copies

          -- RM block j of trial i decodes to a wrong symbol.
          block-wrong : Fin n → Fin z → Data.Bool.Base.Bool
          block-wrong j i = not (does (RM.decode (Codec.block (received-word i) j) HQC.MaximumLikelihood.≟ intended i j))

          private
            symbol-block-point : ∀ j i → block-wrong j i ≡ false →
              Symbols.wrong _≟_ (lookup (received i) j) (lookup (RS.encode g (message i)) j) ≡ false
            symbol-block-point j i ok = let c = lookup (RS.encode g (message i)) j in
              trans (cong (λ b → Symbols.wrong _≟_ b c)
                (trans (VP.lookup∘tabulate (λ j → fromSymbol (RM.decode (Codec.block (received-word i) j))) j)
                  (trans (cong fromSymbol (holds (RM.decode (Codec.block (received-word i) j) HQC.MaximumLikelihood.≟ intended i j) ok)) (section c))))
                (cong not (dec-true (c ≟ c) refl))

            symbol-block : ∀ j → mass weight (λ i → Symbols.wrong _≟_ (lookup (received i) j) (lookup (RS.encode g (message i)) j))
              ≤ mass weight (block-wrong j)
            symbol-block j = mass-mono weight _ _ (symbol-block-point j)

            contrapositive : ∀ {a b : Data.Bool.Base.Bool} → (b ≡ false → a ≡ false) → a ≡ true → b ≡ true
            contrapositive {b = true} h e = refl
            contrapositive {b = false} h e with () ← trans (sym e) (h refl)

          -- For every k (no independence among blocks):
          --   C(t + 1, k)·Pr[key ≠ sent] ≤ Σ_{|S| = k} Pr[every RM block in S decodes wrongly].
          -- k = 1 gives the first-moment bound behind `key-failure-blocks`.
          key-failure-joint : ∀ k → choose (suc t) k * mass weight key-failed
            ≤ FM.conjunction-sum weight k block-wrong (λ _ → true)
          key-failure-joint k = N.≤-trans
            (Symbols.decoder-factorial _≟_ equal (λ a → dec-true (equal? a a) refl) sent got weight
              received (λ i → RS.encode g (message i)) t (λ i ok → honest-seeded (seed i) (message i) (salt i) ok) k)
            (FB.conjunction-sum-mono (Count.nonneg weight) k (λ j i → contrapositive (symbol-block-point j i)) (λ _ e → e))

          -- Conditional DFR: if every set S of k RM blocks has
          -- Pr[every block in S decodes wrongly] ≤ q, then
          --   C(t + 1, k)·Pr[key ≠ sent] ≤ C(n, k)·q.
          key-failure-uniform : ∀ k q → (∀ s → FM.count s ≡ k → mass weight (FM.conj block-wrong s) ≤ q) →
            choose (suc t) k * mass weight key-failed ≤ choose n k * q
          key-failure-uniform k q h = N.≤-trans (key-failure-joint k)
            (Relation.Binary.PropositionalEquality.subst (λ c → FM.conjunction-sum weight k block-wrong (λ _ → true) ≤ c * q)
              (ofℕ-count (choose n k)) (FB.conjunction-sum-bound weight k block-wrong (λ _ → true) q h))

          key-failure-blocks : suc t * mass weight key-failed
            ≤ sum (λ j → sum (λ a → mass weight (ML.S.competes (λ i → intended i j)
                (λ i → ML.error (intended i j) (Codec.block (received-word i) j)) a)))
          key-failure-blocks = N.≤-trans key-failure-symbols (Count.sum-mono (λ j → N.≤-trans (symbol-block j)
            (ML.block-failure (Count.nonneg weight) (λ i → intended i j) (λ i → Codec.block (received-word i) j))))

      module Trials {z : ℕ} (weight : Fin z → ℕ)
        (h x y : Fin z → Coding.Binary.Word (suc predN)) (m : Fin z → Vec Byte k)
        (r₁ r₂ e : Fin z → Coding.Binary.Word (suc predN)) where
        open Codec.Ring.Trials predN embed weight h x y m r₁ r₂ e using (received; failed)

        wrong : Fin z → ℕ
        wrong i = symbol-errors (m i) (x i) (y i) (r₁ i) (r₂ i) (e i)

        outside-radius : Fin z → Data.Bool.Base.Bool
        outside-radius i = not (does (wrong i N.≤? t))

        failure-mass : mass weight failed ≤ mass weight outside-radius
        failure-mass = HQC.Failure.mass-mono weight failed outside-radius covered
          where
          covered : ∀ i → outside-radius i ≡ false → failed i ≡ false
          covered i good = cong not (dec-true (VP.≡-dec _≟_ (received i) (m i))
            (decrypt-outer (h i) (x i) (y i) (m i) (r₁ i) (r₂ i) (e i)
              (holds (wrong i N.≤? t) good)))

module Code = Family 7 C.symbol C.pack C.pack-symbol C.wireBit
