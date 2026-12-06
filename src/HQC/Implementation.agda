{-# OPTIONS --safe --without-K #-}
-- An executable HQC KEM following the reference implementation v5.1.0
-- (src/common/hqc-kem.c, src/ref/hqc.c, src/ref/vector.c, src/ref/parsing.c).
--
-- Reused verified definitions: `SaltedKEM.Transform` (encapsulation, and
-- decapsulation with implicit rejection), the concatenated code
-- (`Concatenated.Family.encode`, `decode`), `FloydSupport.deduplicate`
-- (through `deduplicate′-spec`).
-- Written here: the product by a sparse word (`multiply`), both
-- fixed-weight samplers, byte packing and the wire layout of the code.
--
-- Long words and byte strings are `Seq`, a list type of our own: the
-- JavaScript backend compiles the builtin List to arrays, on which every
-- cons and match copies the array. Supports (at most ω_r positions) stay
-- builtin lists.
--
-- External primitives (module parameters): SHAKE256 (`xof s m`: the first m
-- output bytes for input s), SHA3-256 and SHA3-512. Key generation reads at
-- most `fuel` 24-bit candidates for y and x together and gives `nothing`
-- if they run out (`KeygenSampler.hqc1/3/5-fuel` bound that probability).
module HQC.Implementation where

open import Data.Bool.Base using (Bool; true; false; not; _∧_; _xor_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _/_; _%_; _<ᵇ_; NonZero)
open import Data.Fin.Base using (Fin)
open import Data.List.Base as L using (List; []; _∷_)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂)
open import Data.Nat.Properties using (+-identityʳ)
open import HQC.Byte using (Byte; byte; number; lowBits)
import HQC.SaltedKEM as KEM
import HQC.Concatenated as C
open import Probability.FloydSupport using (member; deduplicate)

------------------------------------------------------------------------
-- Sequences.

infixr 5 _∷_
data Seq (A : Set) : Set where
  [] : Seq A
  _∷_ : A → Seq A → Seq A

module _ {A : Set} where
  infixr 5 _++_
  _++_ : Seq A → Seq A → Seq A
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  take drop : ℕ → Seq A → Seq A
  take zero xs = []
  take (suc m) [] = []
  take (suc m) (x ∷ xs) = x ∷ take m xs
  drop zero xs = xs
  drop (suc m) [] = []
  drop (suc m) (x ∷ xs) = drop m xs

  -- The first m entries, padded with a default value.
  pad : (m : ℕ) → A → Seq A → Vec A m
  pad zero a xs = []
  pad (suc m) a [] = a ∷ pad m a []
  pad (suc m) a (x ∷ xs) = x ∷ pad m a xs

  fromVec : ∀ {m} → Vec A m → Seq A
  fromVec [] = []
  fromVec (x ∷ xs) = x ∷ fromVec xs

-- m results of a reader, and what it leaves.
chunk : ∀ {A X : Set} (m : ℕ) → (Seq X → A × Seq X) → Seq X → Vec A m × Seq X
chunk zero f xs = [] , xs
chunk (suc m) f xs with f xs
... | a , rest with chunk m f rest
...   | as , rest′ = a ∷ as , rest′

concatMap : ∀ {A B : Set} → (A → Seq B) → Seq A → Seq B
concatMap f [] = []
concatMap f (x ∷ xs) = f x ++ concatMap f xs

------------------------------------------------------------------------
-- Bits and bytes, least significant bit first (the C memory layout).

Bits = Seq Bool
Bytes = Seq Byte

bits : Bytes → Bits
bits = concatMap fromVec

-- c bytes from the first 8c bits (zero padded).
bytes : ℕ → Bits → Bytes
bytes zero bs = []
bytes (suc c) bs = pad 8 false bs ∷ bytes c (drop 8 bs)

-- `HQC.Byte.number` with one recursive call: the JavaScript backend
-- duplicates the `let` of `number`, which makes it exponential there
-- (`value-number`).
value : ∀ {m} → Vec Bool m → ℕ
value [] = 0
value (false ∷ bs) = 2 * value bs
value (true ∷ bs) = suc (2 * value bs)

value-number : ∀ {m} (bs : Vec Bool m) → value bs ≡ number bs
value-number [] = refl
value-number (false ∷ bs) rewrite value-number bs = cong (number bs +_) (+-identityʳ (number bs))
value-number (true ∷ bs) rewrite value-number bs = cong (λ k → suc (number bs + k)) (+-identityʳ (number bs))

-- Little-endian numbers of c bytes each.
littleEndian : Bytes → ℕ
littleEndian [] = 0
littleEndian (b ∷ bs) = value b + 256 * littleEndian bs

numbers : ℕ → ℕ → Bytes → List ℕ
numbers c zero bs = []
numbers c (suc m) bs = littleEndian (take c bs) ∷ numbers c m (drop c bs)

-- Equality of bit vectors as a Boolean function. Decision procedures built
-- with the standard library's `map′` do not terminate in the strict
-- JavaScript backend, which evaluates their proof components.
sameBits : ∀ {m} → Vec Bool m → Vec Bool m → Bool
sameBits [] [] = true
sameBits (a ∷ as) (b ∷ bs) = not (a xor b) ∧ sameBits as bs

sameBits-refl : ∀ {m} (v : Vec Bool m) → sameBits v v ≡ true
sameBits-refl [] = refl
sameBits-refl (false ∷ v) = sameBits-refl v
sameBits-refl (true ∷ v) = sameBits-refl v

sameBits-sound : ∀ {m} (a b : Vec Bool m) → sameBits a b ≡ true → a ≡ b
sameBits-sound [] [] e = refl
sameBits-sound (false ∷ a) (false ∷ b) e = cong (false ∷_) (sameBits-sound a b e)
sameBits-sound (true ∷ a) (true ∷ b) e = cong (true ∷_) (sameBits-sound a b e)
sameBits-sound (false ∷ a) (true ∷ b) ()
sameBits-sound (true ∷ a) (false ∷ b) ()

xorBits : Bits → Bits → Bits
xorBits (a ∷ as) (b ∷ bs) = (a xor b) ∷ xorBits as bs
xorBits _ _ = []

-- Coordinates i, …, i + m − 1 of the word with support s.
indicator′ : ℕ → ℕ → List ℕ → Bits
indicator′ zero i s = []
indicator′ (suc m) i s = member i s ∷ indicator′ m (suc i) s

indicator : ℕ → List ℕ → Bits
indicator n = indicator′ n 0

------------------------------------------------------------------------
-- `FloydSupport.deduplicate`, with the shared tail passed as an argument:
-- the JavaScript backend copies `where` definitions to each use, which
-- makes `deduplicate` exponential there.

repair : ℕ → ℕ → List ℕ → List ℕ
repair i s rest with member s rest
... | true = i ∷ rest
... | false = s ∷ rest

deduplicate′ : ℕ → List ℕ → List ℕ
deduplicate′ i [] = []
deduplicate′ i (s ∷ ss) = repair i s (deduplicate′ (suc i) ss)

deduplicate′-spec : ∀ i ss → deduplicate′ i ss ≡ deduplicate i ss
deduplicate′-spec i [] = refl
deduplicate′-spec i (s ∷ ss) rewrite deduplicate′-spec (suc i) ss with member s (deduplicate (suc i) ss)
... | true = refl
... | false = refl

------------------------------------------------------------------------
-- Fixed-weight samplers on ring length n.

module _ (n : ℕ) .{{_ : NonZero n}} where

  -- `vect_generate_random_support1`: 24-bit candidates c < T, reduced
  -- mod n, repeats skipped; m positions are still missing. The reference
  -- reduces with `barrett_reduce`, which computes c mod n for c < 2³²
  -- (`Barrett.barrett-correct`).
  support1 : (T m : ℕ) → List ℕ → List ℕ → Maybe (List ℕ × List ℕ)
  support1 T zero chosen cs = just (chosen , cs)
  support1 T (suc m) chosen [] = nothing
  -- Matching, not `if_then_else_`: the strict JavaScript backend evaluates
  -- both arguments of a function.
  support1 T (suc m) chosen (c ∷ cs) with (c <ᵇ T) ∧ not (member (c % n) chosen)
  ... | true = support1 T m (c % n ∷ chosen) cs
  ... | false = support1 T (suc m) chosen cs

  -- `hqc_pke_keygen`: y, then x, of weight ω each, from one candidate stream.
  keypair : (T ω : ℕ) → List ℕ → Maybe (List ℕ × List ℕ)
  keypair T ω cs with support1 T ω L.[] cs
  ... | nothing = nothing
  ... | just (y , rest) with support1 T ω L.[] rest
  ...   | nothing = nothing
  ...   | just (x , _) = just (y , x)

  -- `vect_generate_random_support2`: support[i] = i + ⌊word_i·(n − i)/2³²⌋,
  -- then the backward repair of `FloydSupport.deduplicate`.
  values : ℕ → List ℕ → List ℕ
  values i [] = []
  values i (x ∷ xs) = (i + (x * (n ∸ i)) / 2 ^ 32) ∷ values (suc i) xs

  support2 : List ℕ → List ℕ
  support2 ws = deduplicate′ 0 (values 0 ws)

------------------------------------------------------------------------
-- Product of a sparse word (support ts) and a dense word v of length n in
-- F₂[X]/(Xⁿ − 1): Σ_{t ∈ ts} Xᵗ·v. Coordinate i of Xᵗ·v is v((n − t + i) mod n),
-- the summand of `Sparse.multiplyAt`.

rotate : ℕ → Bits → Bits
rotate k v = drop k v ++ take k v

zeros : ℕ → Bits
zeros zero = []
zeros (suc m) = false ∷ zeros m

multiply : ℕ → List ℕ → Bits → Bits
multiply n ts v = L.foldr (λ t acc → xorBits (rotate (n ∸ t) v) acc) (zeros n) ts

------------------------------------------------------------------------
-- The concatenated code on the wire: block i, copy j, coordinate s at
-- position (i·copies + j)·128 + wireBit s.

module Wire (n₁ copies : ℕ) where

  -- Coordinates in wire order: offset o carries the path of o xor 7,
  -- most significant bit first (`Concatenated.wireBit`).
  path : ℕ → Vec Bool 7
  path o = V.reverse (lowBits 7 ((o / 8) * 8 + (7 ∸ o % 8)))

  paths : Vec (Vec Bool 7) 128
  paths = V.map (λ i → path (Data.Fin.Base.toℕ i)) (V.allFin 128)
    where import Data.Fin.Base

  toWire : (Fin n₁ × Fin copies × Vec Bool 7 → Bool) → Bits
  toWire w = concatMap (λ i → concatMap (λ j → fromVec (V.map (λ s → w (i , j , s)) paths))
                          (fromVec (V.allFin copies))) (fromVec (V.allFin n₁))

  select : Vec (Vec (Vec Bool 128) copies) n₁ → Fin n₁ × Fin copies × Vec Bool 7 → Bool
  select blocks (i , j , s) = lookup (lookup (lookup blocks i) j) (C.wireBit s)

  -- `select` is applied to the chunked blocks, so the JavaScript backend
  -- builds them once per word, not once per lookup.
  fromWire : Bits → Fin n₁ × Fin copies × Vec Bool 7 → Bool
  fromWire bs = select (proj₁ (chunk n₁ (chunk copies (λ xs → pad 128 false xs , drop 128 xs)) bs))

------------------------------------------------------------------------
-- Byte layouts of `src/ref/parsing.c`: words of n and ℓ bits in uBytes and
-- vBytes bytes, low bits first, padding bits zero.

module Layouts (n ℓ uBytes vBytes : ℕ) where

  -- Ciphertext u ‖ v (`hqc_ciphertext_to_string` without the salt).
  serialize : Bits × Bits → Bytes
  serialize (u , v) = bytes uBytes u ++ bytes vBytes v

  -- `hqc_ciphertext_from_string`: padding bits are ignored.
  parse : Bytes → Bits × Bits
  parse c = take n (bits (take uBytes c)) , take ℓ (bits (drop uBytes c))

  -- Public key seed_ek ‖ s (`hqc_public_key_to_string`).
  publicKey : Bytes → Bits → Bytes
  publicKey seed s = seed ++ bytes uBytes s

  parsePublic : Bytes → Bytes × Bits
  parsePublic ek = take 32 ek , take n (bits (drop 32 ek))

------------------------------------------------------------------------
-- `hqc_pke_decrypt`: decode(v − truncate(u·y)).

module Decryption (n n₁ copies wire uBytes vBytes : ℕ) {M : Set}
                  (decode : (Fin n₁ × Fin copies × Vec Bool 7 → Bool) → M) where
  open Wire n₁ copies using (fromWire)
  open Layouts n wire uBytes vBytes using (parse)

  decrypt : List ℕ → Bytes → M
  decrypt y c = decode (fromWire (xorBits v (take wire (multiply n y u))))
    where
    u = proj₁ (parse c)
    v = proj₂ (parse c)

------------------------------------------------------------------------
-- One parameter set.

module Level (n : ℕ) .{{_ : NonZero n}} (ω ωr ωe T : ℕ)
             (k n₁ copies : ℕ) (wire uBytes vBytes fuel : ℕ)
             (encode : Vec Byte k → Fin n₁ × Fin copies × Vec Bool 7 → Bool)
             (decode : (Fin n₁ × Fin copies × Vec Bool 7 → Bool) → Vec Byte k)
             (xof : Bytes → ℕ → Bytes) (sha3-256 sha3-512 : Bytes → Bytes) where

  open Wire n₁ copies
  open Layouts n wire uBytes vBytes
  open Decryption n n₁ copies wire uBytes vBytes decode public

  -- `vect_set_random`: the first n bits of the stream.
  random : Bytes → Bits
  random seed = take n (bits (xof seed uBytes))

  -- `hqc_pke_keygen`: (ek, y) with ek = seed_ek ‖ (x + y·h).
  keygenPKE : Bytes → Maybe (Bytes × List ℕ)
  keygenPKE seed with sha3-512 (seed ++ byte 2 ∷ [])
  ... | pair with keypair n T ω (numbers 3 fuel (xof (take 32 pair) (3 * fuel)))
  ...   | nothing = nothing
  ...   | just (y , x) = just (publicKey (drop 32 pair) (xorBits (indicator n x) (multiply n y (random (drop 32 pair)))) , y)

  -- `hqc_pke_encrypt`: u ‖ v.
  encryptWords : Bytes → Vec Byte k → Bytes → Bits × Bits
  encryptWords ek m θ = u , v
    where
    h = random (proj₁ (parsePublic ek))
    s = proj₂ (parsePublic ek)
    ws = numbers 4 (ωr + ωe + ωr) (xof θ (4 * (ωr + ωe + ωr)))
    r₂ = support2 n (L.take ωr ws)
    e = support2 n (L.take ωe (L.drop ωr ws))
    r₁ = support2 n (L.drop (ωr + ωe) ws)
    u = xorBits (indicator n r₁) (multiply n r₂ h)
    v = xorBits (toWire (encode m)) (take wire (xorBits (multiply n r₂ s) (indicator n e)))

  encrypt : Bytes → Vec Byte k → Bytes → Bytes
  encrypt ek m θ = serialize (encryptWords ek m θ)

  equal : Bytes → Bytes → Bool
  equal [] [] = true
  equal (a ∷ as) (b ∷ bs) = sameBits a b ∧ equal as bs
  equal _ _ = false

  same : ∀ c → equal c c ≡ true
  same [] = refl
  same (a ∷ as) rewrite sameBits-refl a = same as

  sound : ∀ a b → equal a b ≡ true → a ≡ b
  sound [] [] e = refl
  sound (a ∷ as) (b ∷ bs) e with sameBits a b in eq
  ... | true = cong₂ _∷_ (sameBits-sound a b eq) (sound as bs e)
  sound [] (_ ∷ _) ()
  sound (_ ∷ _) [] ()

  -- Key expansion of `hqc_kem_keygen_internal` and `hqc_kem_decaps_internal`:
  -- seed_pke ‖ σ = SHAKE256(seed_kem ‖ k). Exhaustion gives an empty key.
  expand : Bytes → Bytes × List ℕ × Vec Byte k
  expand seed with xof (seed ++ byte k ∷ []) (32 + k)
  ... | out with keygenPKE (take 32 out)
  ...   | just (ek , y) = ek , y , pad k (byte 0) (drop 32 out)
  ...   | nothing = [] , L.[] , pad k (byte 0) (drop 32 out)

  -- H(ek) and the implicit-rejection key J(H(ek), σ, u ‖ v, salt).
  hashKey : Bytes → Bytes
  hashKey ek = sha3-256 (ek ++ byte 1 ∷ [])

  rejectKey : Bytes → Vec Byte k → Bytes × Bytes → Bytes
  rejectKey d σ ct = sha3-256 (d ++ fromVec σ ++ proj₁ ct ++ proj₂ ct ++ byte 3 ∷ [])

  open KEM.Transform {Seed = Bytes} {PK = Bytes} {SK = List ℕ} {Message = Vec Byte k} {Salt = Bytes}
    {Key = Bytes} {Coins = Bytes} {Digest = Bytes} {Cipher = Bytes}
    expand
    hashKey
    (λ d m salt → let o = sha3-512 (d ++ fromVec m ++ salt ++ byte 0 ∷ []) in take 32 o , drop 32 o)
    rejectKey
    encrypt decrypt equal same
    public

  -- Ciphertexts that no message and coins produce under the public key,
  -- for example those with nonzero padding bits in u, decapsulate to the
  -- implicit-rejection key (`SaltedKEM.Transform.outside-image`).
  rejects-outside = outside-image sound

  -- The KEM on byte strings, as in the known-answer tests.
  keygen : Bytes → Maybe (Bytes × Bytes)
  keygen seed with keygenPKE (take 32 (xof (seed ++ byte k ∷ []) 32))
  ... | just (ek , _) = just (ek , seed)
  ... | nothing = nothing

  encapsulate : Bytes → Bytes → Bytes → Bytes × Bytes
  encapsulate ek m salt with encaps ek (pad k (byte 0) m) salt
  ... | key , c , s = key , c ++ s

  decapsulate : Bytes → Bytes → Bytes
  decapsulate sk ct = decaps sk (take (uBytes + vBytes) ct , drop (uBytes + vBytes) ct)
