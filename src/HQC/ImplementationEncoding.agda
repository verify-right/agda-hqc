{-# OPTIONS --safe --without-K #-}
-- Byte encodings of `HQC.Implementation`.
--
-- * Bits and bytes: `unpack-pack` (a word of m ≤ 8c bits survives packing
--   into c bytes), `pack-unpack` (bytes survive unpacking).
-- * Layouts (n-bit u, ℓ-bit v, uBytes and vBytes bytes):
--   `parse-serialize`, `parsePublic-publicKey` (round trips under length
--   conditions); `Canonical c` (all padding bits of c are zero);
--   `serialize-canonical` (serialized words are canonical, for words no
--   longer than n and ℓ); `serialize-parse` (a canonical byte string of
--   length uBytes + vBytes is the serialization of its parse).
-- * Specification layout (`HQC.Serialization.Layout`): `bytes-serialize`,
--   `take-parse` (executable packing and parsing are its serialize and
--   parse, so its `serialize-parse` and `Canonical` apply).
-- * Numbers: `numbers c` reads numbers below 2^(8c) (`numbers-below`); the
--   24-bit key-generation candidates are in the range of
--   `Barrett.barrett-correct`.
module HQC.ImplementationEncoding where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ-fromℕ<)
open import Data.Vec.Base as V using (Vec; []; _∷_)
import Data.Vec.Properties as VP
import HQC.Serialization as S
open import Data.List.Base as L using (List)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import HQC.Byte using (Byte; number)
open import HQC.Implementation using (Seq; Bits; Bytes; []; _∷_; _++_; take; drop; pad; fromVec; bits; bytes; value; value-number; littleEndian; numbers; module Layouts)
open import HQC.SeqProperties using (at; length; at-take; at-drop; length-take; length-drop; at-++ˡ; at-++ʳ; length-++)
open import HQC.ImplementationWire using (at-fromVec; length-fromVec; lookup-pad)

------------------------------------------------------------------------
-- Sequences.

-- Bit sequences are determined by their length and coordinates.
at-ext : ∀ a b → length a ≡ length b → (∀ i → i < length a → at a i ≡ at b i) → a ≡ b
at-ext [] [] _ _ = refl
at-ext (x ∷ a) (y ∷ b) e h = cong₂ _∷_ (h 0 (s≤s z≤n)) (at-ext a b (NP.suc-injective e) (λ i lt → h (suc i) (s≤s lt)))

at-beyond : ∀ xs i → length xs ≤ i → at xs i ≡ false
at-beyond [] i _ = refl
at-beyond (x ∷ xs) (suc i) (s≤s le) = at-beyond xs i le

module _ {A : Set} where
  take-++ : ∀ (a b : Seq A) → take (length a) (a ++ b) ≡ a
  take-++ [] b with b
  ... | [] = refl
  ... | _ ∷ _ = refl
  take-++ (x ∷ a) b = cong (x ∷_) (take-++ a b)

  drop-++ : ∀ (a b : Seq A) → drop (length a) (a ++ b) ≡ b
  drop-++ [] b = refl
  drop-++ (x ∷ a) b = drop-++ a b

  take-drop : ∀ k (c : Seq A) → take k c ++ drop k c ≡ c
  take-drop zero c = refl
  take-drop (suc k) [] = refl
  take-drop (suc k) (x ∷ c) = cong (x ∷_) (take-drop k c)

  pad-fromVec : ∀ {m} (a : A) (v : Vec A m) r → pad m a (fromVec v ++ r) ≡ v
  pad-fromVec a [] r = refl
  pad-fromVec a (x ∷ v) r = cong (x ∷_) (pad-fromVec a v r)

  drop-fromVec : ∀ {m} (v : Vec A m) r → drop m (fromVec v ++ r) ≡ r
  drop-fromVec [] r = refl
  drop-fromVec (x ∷ v) r = drop-fromVec v r

length-take≤ : ∀ {A : Set} k (xs : Seq A) → length (take k xs) ≤ k
length-take≤ zero xs = z≤n
length-take≤ (suc k) [] = z≤n
length-take≤ (suc k) (x ∷ xs) = s≤s (length-take≤ k xs)

-- pad m false reads only the first m coordinates.
pad-cong : ∀ m xs ys → (∀ i → i < m → at xs i ≡ at ys i) → pad m false xs ≡ pad m false ys
pad-cong zero xs ys h = refl
pad-cong (suc m) [] [] h = refl
pad-cong (suc m) [] (y ∷ ys) h = cong₂ _∷_ (h 0 (s≤s z≤n)) (pad-cong m [] ys (λ i lt → trans (at-beyond [] i z≤n) (h (suc i) (s≤s lt))))
pad-cong (suc m) (x ∷ xs) [] h = cong₂ _∷_ (h 0 (s≤s z≤n)) (pad-cong m xs [] (λ i lt → trans (h (suc i) (s≤s lt)) (at-beyond [] (suc i) z≤n)))
pad-cong (suc m) (x ∷ xs) (y ∷ ys) h = cong₂ _∷_ (h 0 (s≤s z≤n)) (pad-cong m xs ys (λ i lt → h (suc i) (s≤s lt)))

------------------------------------------------------------------------
-- Bits and bytes.

length-bytes : ∀ c bs → length (bytes c bs) ≡ c
length-bytes zero bs = refl
length-bytes (suc c) bs = cong suc (length-bytes c (drop 8 bs))

length-bits : ∀ B → length (bits B) ≡ 8 * length B
length-bits [] = refl
length-bits (b ∷ B) = trans (length-++ (fromVec b) (bits B)) (trans (cong₂ _+_ (length-fromVec b) (length-bits B)) (sym (NP.*-suc 8 (length B))))

-- Coordinate i < 8c of the packed word is coordinate i of the word.
at-bits-bytes : ∀ c bs i → i < 8 * c → at (bits (bytes c bs)) i ≡ at bs i
at-bits-bytes (suc c) bs i lt with i NP.<? 8
... | yes i<8 = trans (at-++ˡ (fromVec (pad 8 false bs)) _ i (subst (i <_) (sym (length-fromVec (pad 8 false bs))) i<8))
                (trans (cong (at (fromVec (pad 8 false bs))) (sym (toℕ-fromℕ< i<8)))
                (trans (at-fromVec (pad 8 false bs) (fromℕ< i<8))
                (trans (lookup-pad bs (fromℕ< i<8)) (cong (at bs) (toℕ-fromℕ< i<8)))))
... | no i≮8 = trans (cong (at (bits (bytes (suc c) bs))) split)
                (trans (at-++ʳ (fromVec (pad 8 false bs)) (bits (bytes c (drop 8 bs))) j)
                (trans (at-bits-bytes c (drop 8 bs) j j<)
                (trans (at-drop 8 bs j) (cong (at bs) (NP.m+[n∸m]≡n 8≤i)))))
  where
  8≤i = NP.≮⇒≥ i≮8
  j = i ∸ 8
  split : i ≡ length (fromVec (pad 8 false bs)) + j
  split = trans (sym (NP.m+[n∸m]≡n 8≤i)) (cong (_+ j) (sym (length-fromVec (pad 8 false bs))))
  j< : j < 8 * c
  j< = NP.+-cancelˡ-< 8 j (8 * c) (subst (_< 8 + 8 * c) (sym (NP.m+[n∸m]≡n 8≤i)) (subst (i <_) (NP.*-suc 8 c) lt))

at-bits-bytes′ : ∀ c bs → length bs ≤ 8 * c → ∀ i → at (bits (bytes c bs)) i ≡ at bs i
at-bits-bytes′ c bs le i with i NP.<? 8 * c
... | yes lt = at-bits-bytes c bs i lt
... | no ¬lt = trans (at-beyond (bits (bytes c bs)) i (subst (_≤ i) (sym (trans (length-bits (bytes c bs)) (cong (8 *_) (length-bytes c bs)))) (NP.≮⇒≥ ¬lt)))
                     (sym (at-beyond bs i (NP.≤-trans le (NP.≮⇒≥ ¬lt))))

-- A word of m ≤ 8c bits survives packing into c bytes.
unpack-pack : ∀ c bs m → length bs ≡ m → m ≤ 8 * c → take m (bits (bytes c bs)) ≡ bs
unpack-pack c bs m len le = at-ext (take m (bits (bytes c bs))) bs
  (trans (length-take m _ (subst (m ≤_) (sym (trans (length-bits (bytes c bs)) (cong (8 *_) (length-bytes c bs)))) le)) (sym len))
  (λ i lt → let i<m = subst (i <_) (length-take m _ (subst (m ≤_) (sym (trans (length-bits (bytes c bs)) (cong (8 *_) (length-bytes c bs)))) le)) lt
            in trans (at-take m _ i i<m) (at-bits-bytes c bs i (NP.<-≤-trans i<m le)))

-- Bytes survive unpacking.
pack-unpack : ∀ B → bytes (length B) (bits B) ≡ B
pack-unpack [] = refl
pack-unpack (b ∷ B) = cong₂ _∷_ (pad-fromVec false b (bits B))
                        (trans (cong (bytes (length B)) (drop-fromVec b (bits B))) (pack-unpack B))

-- bytes c reads only the first 8c coordinates.
bytes-cong : ∀ c xs ys → (∀ i → i < 8 * c → at xs i ≡ at ys i) → bytes c xs ≡ bytes c ys
bytes-cong zero xs ys h = refl
bytes-cong (suc c) xs ys h = cong₂ _∷_
  (pad-cong 8 xs ys (λ i lt → h i (NP.<-≤-trans lt (NP.m≤m+n 8 (8 * c)) |> subst (i <_) (sym (NP.*-suc 8 c)))))
  (bytes-cong c (drop 8 xs) (drop 8 ys) (λ i lt → trans (at-drop 8 xs i) (trans (h (8 + i) (subst (8 + i <_) (sym (NP.*-suc 8 c)) (NP.+-monoʳ-< 8 lt))) (sym (at-drop 8 ys i)))))
  where
  _|>_ : ∀ {A B : Set} → A → (A → B) → B
  x |> f = f x

------------------------------------------------------------------------
-- Layouts.

module LayoutProperties (n ℓ uBytes vBytes : ℕ) where
  open Layouts n ℓ uBytes vBytes

  parse-serialize : ∀ u v → length u ≡ n → n ≤ 8 * uBytes → length v ≡ ℓ → ℓ ≤ 8 * vBytes →
    parse (serialize (u , v)) ≡ (u , v)
  parse-serialize u v lu nu lv nv = cong₂ _,_
    (trans (cong (λ x → take n (bits x)) (subst (λ k → take k (bytes uBytes u ++ bytes vBytes v) ≡ bytes uBytes u) (length-bytes uBytes u) (take-++ (bytes uBytes u) _)))
           (unpack-pack uBytes u n lu nu))
    (trans (cong (λ x → take ℓ (bits x)) (subst (λ k → drop k (bytes uBytes u ++ bytes vBytes v) ≡ bytes vBytes v) (length-bytes uBytes u) (drop-++ (bytes uBytes u) _)))
           (unpack-pack vBytes v ℓ lv nv))

  parsePublic-publicKey : ∀ seed s → length seed ≡ 32 → length s ≡ n → n ≤ 8 * uBytes →
    parsePublic (publicKey seed s) ≡ (seed , s)
  parsePublic-publicKey seed s ls lsn nu = cong₂ _,_
    (subst (λ k → take k (seed ++ bytes uBytes s) ≡ seed) ls (take-++ seed _))
    (trans (cong (λ x → take n (bits x)) (subst (λ k → drop k (seed ++ bytes uBytes s) ≡ bytes uBytes s) ls (drop-++ seed _)))
           (unpack-pack uBytes s n lsn nu))

  -- All padding bits are zero.
  Canonical : Bytes → Set
  Canonical c = (∀ i → n ≤ i → at (bits (take uBytes c)) i ≡ false)
              × (∀ i → ℓ ≤ i → at (bits (drop uBytes c)) i ≡ false)

  length-serialize : ∀ w → length (serialize w) ≡ uBytes + vBytes
  length-serialize (u , v) = trans (length-++ (bytes uBytes u) _) (cong₂ _+_ (length-bytes uBytes u) (length-bytes vBytes v))

  serialize-canonical : ∀ u v → length u ≤ n → n ≤ 8 * uBytes → length v ≤ ℓ → ℓ ≤ 8 * vBytes → Canonical (serialize (u , v))
  serialize-canonical u v lu nu lv nv =
    (λ i n≤i → trans (cong (λ x → at (bits x) i) (subst (λ k → take k (bytes uBytes u ++ bytes vBytes v) ≡ bytes uBytes u) (length-bytes uBytes u) (take-++ (bytes uBytes u) _)))
               (trans (at-bits-bytes′ uBytes u (NP.≤-trans lu nu) i) (at-beyond u i (NP.≤-trans lu n≤i)))) ,
    (λ i ℓ≤i → trans (cong (λ x → at (bits x) i) (subst (λ k → drop k (bytes uBytes u ++ bytes vBytes v) ≡ bytes vBytes v) (length-bytes uBytes u) (drop-++ (bytes uBytes u) _)))
               (trans (at-bits-bytes′ vBytes v (NP.≤-trans lv nv) i) (at-beyond v i (NP.≤-trans lv ℓ≤i))))

  -- A byte string of c bytes whose bits from m on are zero is the packing of its first m bits.
  private
    repack : ∀ c B m → length B ≡ c → (∀ i → m ≤ i → at (bits B) i ≡ false) → bytes c (take m (bits B)) ≡ B
    repack c B m len pad0 = trans (bytes-cong c (take m (bits B)) (bits B) agree) (subst (λ k → bytes k (bits B) ≡ B) len (pack-unpack B))
      where
      agree : ∀ i → i < 8 * c → at (take m (bits B)) i ≡ at (bits B) i
      agree i _ with i NP.<? m
      ... | yes lt = at-take m (bits B) i lt
      ... | no ¬lt = trans (at-beyond (take m (bits B)) i (NP.≤-trans (length-take≤ m (bits B)) (NP.≮⇒≥ ¬lt))) (sym (pad0 i (NP.≮⇒≥ ¬lt)))

  serialize-parse : ∀ c → length c ≡ uBytes + vBytes → Canonical c → serialize (parse c) ≡ c
  serialize-parse c len (cu , cv) = trans
    (cong₂ _++_ (repack uBytes (take uBytes c) n lu cu) (repack vBytes (drop uBytes c) ℓ lv cv))
    (take-drop uBytes c)
    where
    lu : length (take uBytes c) ≡ uBytes
    lu = length-take uBytes c (subst (uBytes ≤_) (sym len) (NP.m≤m+n uBytes vBytes))
    lv : length (drop uBytes c) ≡ vBytes
    lv = trans (length-drop uBytes c) (trans (cong (_∸ uBytes) len) (NP.m+n∸m≡n uBytes vBytes))

------------------------------------------------------------------------
-- Candidates.

private
  double : ∀ m → 2 ^ suc m ≡ 2 ^ m + 2 ^ m
  double m = cong (2 ^ m +_) (NP.*-identityˡ (2 ^ m))

number-below : ∀ {m} (bs : Vec Bool m) → number bs < 2 ^ m
number-below [] = s≤s z≤n
number-below {suc m} (false ∷ bs) = subst (number bs + number bs <_) (sym (double m)) (NP.+-mono-< (number-below bs) (number-below bs))
number-below {suc m} (true ∷ bs) = subst (suc (number bs + number bs) <_) (sym (double m))
  (subst (_≤ 2 ^ m + 2 ^ m) (cong suc (NP.+-suc (number bs) (number bs))) (NP.+-mono-≤ (number-below bs) (number-below bs)))

littleEndian-below : ∀ bs → littleEndian bs < 2 ^ (8 * length bs)
littleEndian-below [] = s≤s z≤n
littleEndian-below (b ∷ bs) = NP.<-≤-trans (NP.+-monoˡ-< (256 * littleEndian bs) (subst (_< 2 ^ 8) (sym (value-number b)) (number-below b)))
  (subst (_≤ 2 ^ (8 * suc (length bs))) (NP.*-suc 256 (littleEndian bs))
    (subst (256 * suc (littleEndian bs) ≤_) (sym (trans (cong (2 ^_) (NP.*-suc 8 (length bs))) (NP.^-distribˡ-+-* 2 8 (8 * length bs))))
      (NP.*-monoʳ-≤ 256 (littleEndian-below bs))))

-- Every number read by `numbers c` is below 2^(8c); for c = 3 (key-generation
-- candidates) below 2²⁴, for c = 4 (encryption words) below 2³².
numbers-below : ∀ c m bs → All (_< 2 ^ (8 * c)) (numbers c m bs)
numbers-below c zero bs = []
numbers-below c (suc m) bs = NP.<-≤-trans (littleEndian-below (take c bs)) (NP.^-monoʳ-≤ 2 (NP.*-monoʳ-≤ 8 (length-take≤ c bs)))
                           ∷ numbers-below c m (drop c bs)

length-numbers : ∀ c m bs → L.length (numbers c m bs) ≡ m
length-numbers c zero bs = refl
length-numbers c (suc m) bs = cong suc (length-numbers c m (drop c bs))

------------------------------------------------------------------------
-- The specification layout (`HQC.Serialization.Layout`): executable packing
-- and parsing compute the specification's serialize and parse.

module _ {A : Set} where
  fromVec-++ : ∀ {a b} (xs : Vec A a) (ys : Vec A b) → fromVec (xs V.++ ys) ≡ fromVec xs ++ fromVec ys
  fromVec-++ [] ys = refl
  fromVec-++ (x ∷ xs) ys = cong (x ∷_) (fromVec-++ xs ys)

  fromVec-subst : ∀ {a b} (e : a ≡ b) (xs : Vec A a) → fromVec (subst (Vec A) e xs) ≡ fromVec xs
  fromVec-subst refl xs = refl

  -- Seq take and drop on a vector of length m + r.
  split-fromVec : ∀ m {r} (xs : Vec A (m + r)) → fromVec xs ≡ fromVec (V.take m xs) ++ fromVec (V.drop m xs)
  split-fromVec m xs = trans (cong fromVec (sym (VP.take++drop≡id m xs))) (fromVec-++ (V.take m xs) (V.drop m xs))

bits-fromVec : ∀ {k} (bs : Vec Byte k) → bits (fromVec bs) ≡ fromVec (S.unpack bs)
bits-fromVec [] = refl
bits-fromVec (b ∷ bs) = trans (cong (fromVec b ++_) (bits-fromVec bs)) (sym (fromVec-++ b (S.unpack bs)))

bytes-pack : ∀ k (bs : Vec Bool (k * 8)) → bytes k (fromVec bs) ≡ fromVec (S.pack k bs)
bytes-pack zero [] = refl
bytes-pack (suc k) bs = cong₂ _∷_
  (trans (cong (pad 8 false) (split-fromVec 8 bs)) (pad-fromVec false (V.take 8 bs) _))
  (trans (cong (bytes k) (trans (cong (drop 8) (split-fromVec 8 bs)) (drop-fromVec (V.take 8 bs) _))) (bytes-pack k (V.drop 8 bs)))

module SpecLayout (n p k : ℕ) (fits : n + p ≡ k * 8) where
  open S.Layout n p k fits using (serialize; parse)

  private
    at-padded : ∀ (xs : Seq Bool) m i → at (xs ++ fromVec (V.replicate m false)) i ≡ at xs i
    at-padded [] m i = trans (at-replicate m i) (sym (at-beyond [] i z≤n))
      where
      at-replicate : ∀ m i → at (fromVec (V.replicate m false)) i ≡ false
      at-replicate zero i = refl
      at-replicate (suc m) zero = refl
      at-replicate (suc m) (suc i) = at-replicate m i
    at-padded (x ∷ xs) m zero = refl
    at-padded (x ∷ xs) m (suc i) = at-padded xs m i

  -- Executable packing of the word w is the specification's serialize w.
  bytes-serialize : ∀ (w : Fin n → Bool) → bytes k (fromVec (V.tabulate w)) ≡ fromVec (serialize w)
  bytes-serialize w = trans
    (bytes-cong k (fromVec (V.tabulate w)) _ (λ i _ → sym (at-padded (fromVec (V.tabulate w)) p i)))
    (trans (cong (bytes k) (sym (trans (fromVec-subst fits _) (fromVec-++ (V.tabulate w) (V.replicate p false)))))
           (bytes-pack k _))

  -- Executable parsing of the bytes bs is the specification's parse bs.
  take-parse : ∀ (bs : Vec Byte k) → take n (bits (fromVec bs)) ≡ fromVec (V.tabulate (parse bs))
  take-parse bs = at-ext (take n (bits (fromVec bs))) (fromVec (V.tabulate (parse bs))) lengths coordinates
    where
    Y = subst (Vec Bool) (sym fits) (S.unpack bs)
    unpacked : bits (fromVec bs) ≡ fromVec (V.take n Y) ++ fromVec (V.drop n Y)
    unpacked = trans (bits-fromVec bs) (trans (sym (fromVec-subst (sym fits) (S.unpack bs))) (split-fromVec n Y))
    long : n ≤ length (bits (fromVec bs))
    long = subst (n ≤_) (sym (trans (cong length unpacked) (trans (length-++ (fromVec (V.take n Y)) _)
             (cong₂ _+_ (length-fromVec (V.take n Y)) (length-fromVec (V.drop n Y)))))) (NP.m≤m+n n p)
    lengths : length (take n (bits (fromVec bs))) ≡ length (fromVec (V.tabulate (parse bs)))
    lengths = trans (length-take n _ long) (sym (length-fromVec (V.tabulate (parse bs))))
    coordinates : ∀ i → i < length (take n (bits (fromVec bs))) → at (take n (bits (fromVec bs))) i ≡ at (fromVec (V.tabulate (parse bs))) i
    coordinates i lt = trans (at-take n _ i i<n)
      (trans (cong (λ x → at x i) unpacked)
      (trans (at-++ˡ (fromVec (V.take n Y)) _ i (subst (i <_) (sym (length-fromVec (V.take n Y))) i<n))
      (trans (cong (at (fromVec (V.take n Y))) (sym (toℕ-fromℕ< i<n)))
      (trans (at-fromVec (V.take n Y) (fromℕ< i<n))
      (trans (sym (VP.lookup∘tabulate (parse bs) (fromℕ< i<n)))
      (trans (sym (at-fromVec (V.tabulate (parse bs)) (fromℕ< i<n))) (cong (at (fromVec (V.tabulate (parse bs)))) (toℕ-fromℕ< i<n))))))))
      where
      i<n : i < n
      i<n = subst (i <_) (length-take n _ long) lt
