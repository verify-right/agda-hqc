{-# OPTIONS --safe --without-K #-}
-- The executable samplers of `HQC.Implementation` compute the sampling
-- algorithms whose output laws are proved in the probability library.
--
-- * `keypair-spec`: on candidates read from draws ws ∈ Fin N^F (as numbers),
--   `keypair` gives `nothing` exactly when `KeygenSampler.Candidates.keygen`
--   does, and otherwise supports y and x whose membership functions are the
--   two weight-ω vectors of `keygen`. Fuel, acceptance (c < T), reduction
--   (c mod n), duplicate rejection and the order in which y and x consume
--   the stream all agree.
-- * `support2-spec`: on words w ∈ Fin N^k (N = 2³² in HQC), position p is
--   in `support2` iff bit p of `FloydLemire.sample` is set
--   (`FloydSupport.support-floyd`, `deduplicate′-spec`).
-- Supports are lists; vectors are functions Fin n → Bool. The agreement is
-- pointwise: `Agrees s U` says that U is the membership function of s.
module HQC.ImplementationSamplers where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
import Data.Bool.Properties as BP
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _/_; _%_; _^_; _≡ᵇ_; _<ᵇ_; NonZero)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Base as F
open import Data.Fin.Properties using (toℕ-fromℕ<)
open import Data.List.Base using (List; []; _∷_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Maybe.Base as Maybe
open import Data.Product.Base using (Σ; _×_; _,_; ∃)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Probability.FixedWeight using (Vector)
open import Probability.RejectionSampling using (empty; insert; eqF)
open import Probability.FloydSupport using (member; support-floyd)
import Probability.FloydSupport as FS
import Probability.FloydLemire as FL
open import HQC.Implementation using (support1; keypair; values; support2; deduplicate′-spec)
import HQC.KeygenSampler as KS

private
  ≡ᵇ-sym : ∀ x y → (x ≡ᵇ y) ≡ (y ≡ᵇ x)
  ≡ᵇ-sym zero zero = refl
  ≡ᵇ-sym zero (suc y) = refl
  ≡ᵇ-sym (suc x) zero = refl
  ≡ᵇ-sym (suc x) (suc y) = ≡ᵇ-sym x y

  eqF-toℕ : ∀ {M} (y z : Fin M) → eqF y z ≡ (toℕ y ≡ᵇ toℕ z)
  eqF-toℕ F.zero F.zero = refl
  eqF-toℕ F.zero (F.suc z) = refl
  eqF-toℕ (F.suc y) F.zero = refl
  eqF-toℕ (F.suc y) (F.suc z) = eqF-toℕ y z

-- Draws as the numbers the executable sampler reads.
draws : ∀ {N F} → Vec (Fin N) F → List ℕ
draws [] = []
draws (d ∷ ws) = toℕ d ∷ draws ws

-- U is the membership function of the support s.
Agrees : ∀ {n} → List ℕ → Vector n → Set
Agrees s U = ∀ z → member (toℕ z) s ≡ U z

------------------------------------------------------------------------
-- Key generation: `support1` and `keypair` against `Sampler.run`.

module Keygen (n k T R : ℕ) .{{nz : NonZero n}} (exact : T ≡ k * n) where
  open KS.Candidates n k T R exact using (N; res; fresh; run; keygen)

  res-toℕ : ∀ d → toℕ (res d) ≡ toℕ d % n
  res-toℕ d = toℕ-fromℕ< _

  -- The acceptance tests agree.
  accepts : ∀ {chosen used} → Agrees chosen used → ∀ d →
    fresh used d ≡ (toℕ d <ᵇ T) ∧ not (member (toℕ d % n) chosen)
  accepts {chosen} {used} ag d = cong (λ b → (toℕ d <ᵇ T) ∧ not b) (trans (sym (ag (res d))) (cong (λ x → member x chosen) (res-toℕ d)))

  inserts : ∀ {chosen used} → Agrees chosen used → ∀ d → Agrees (toℕ d % n ∷ chosen) (insert (res d) used)
  inserts {chosen} {used} ag d z =
    trans (cong₂ _∨_ position (ag z)) (BP.∨-comm (eqF (res d) z) (used z))
    where
    position : (toℕ z ≡ᵇ toℕ d % n) ≡ eqF (res d) z
    position = trans (cong (toℕ z ≡ᵇ_) (sym (res-toℕ d)))
                 (trans (≡ᵇ-sym (toℕ z) (toℕ (res d))) (sym (eqF-toℕ (res d) z)))

  -- What `run` does after the current support is complete.
  continue : Vector n → List ℕ → ∀ F → Vec (Fin N) F → Maybe (List (Vector n))
  continue U [] F ws = just (U ∷ [])
  continue U (m ∷ ms) F ws = Maybe.map (U ∷_) (run F empty m ms ws)

  -- `support1` simulates one support of `run`.
  Simulates : List ℕ → Maybe (List ℕ × List ℕ) → Maybe (List (Vector n)) → Set
  Simulates ms nothing r = r ≡ nothing
  Simulates ms (just (s , rest)) r =
    Σ ℕ λ F → Σ (Vec (Fin N) F) λ ws → Σ (Vector n) λ U →
      rest ≡ draws ws × Agrees s U × r ≡ continue U ms F ws

  step : ∀ F m ms chosen used → Agrees chosen used → ∀ (ws : Vec (Fin N) F) →
    Simulates ms (support1 n T m chosen (draws ws)) (run F used m ms ws)
  step F zero [] chosen used ag ws = F , ws , used , refl , ag , refl
  step F zero (m ∷ ms) chosen used ag ws = F , ws , used , refl , ag , refl
  step zero (suc m) ms chosen used ag [] = refl
  step (suc F) (suc m) ms chosen used ag (d ∷ ws)
    with (toℕ d <ᵇ T) ∧ not (member (toℕ d % n) chosen) in e
  ... | true = subst (Simulates ms (support1 n T m (toℕ d % n ∷ chosen) (draws ws)))
                 (cong (λ b → if b then run F (insert (res d) used) m ms ws else run F used (suc m) ms ws) (sym (trans (accepts {chosen} {used} ag d) e)))
                 (step F m ms (toℕ d % n ∷ chosen) (insert (res d) used) (inserts {chosen} {used} ag d) ws)
  ... | false = subst (Simulates ms (support1 n T (suc m) chosen (draws ws)))
                  (cong (λ b → if b then run F (insert (res d) used) m ms ws else run F used (suc m) ms ws) (sym (trans (accepts {chosen} {used} ag d) e)))
                  (step F (suc m) ms chosen used ag ws)

  agrees-empty : Agrees {n} [] empty
  agrees-empty z = refl

  -- y and x: both `nothing`, or supports whose membership functions are
  -- the two outputs of `keygen`.
  Pair : Maybe (List ℕ × List ℕ) → Maybe (List (Vector n)) → Set
  Pair nothing r = r ≡ nothing
  Pair (just (y , x)) r = Σ (Vector n) λ Y → Σ (Vector n) λ X → Agrees y Y × Agrees x X × r ≡ just (Y ∷ X ∷ [])

  keypair-spec : ∀ F ω (ws : Vec (Fin N) F) → Pair (keypair n T ω (draws ws)) (keygen F ω ws)
  keypair-spec F ω ws with support1 n T ω [] (draws ws) | step F ω (ω ∷ []) [] empty agrees-empty ws
  ... | nothing | r = r
  ... | just (y , rest) | F′ , ws′ , Y , refl , agY , r with support1 n T ω [] (draws ws′) | step F′ ω [] [] empty agrees-empty ws′
  ...   | nothing | r′ = trans r (cong (Maybe.map (Y ∷_)) r′)
  ...   | just (x , _) | F″ , ws″ , X , _ , agX , r′ = Y , X , agY , agX , trans r (cong (Maybe.map (Y ∷_)) r′)

------------------------------------------------------------------------
-- Encryption: `support2` against Floyd's algorithm with Lemire reduction.

module Encryption where
  N = 2 ^ 32
  open FL N using (Words; choices; sample; reduce)

  words : ∀ {k} → Words k → List ℕ
  words {zero} _ = []
  words {suc k} (w , ws) = toℕ w ∷ words ws

  -- support[i] = i + ⌊w·(n − i)/2³²⌋ is position i plus the Lemire choice.
  values-spec : ∀ n .{{_ : NonZero n}} i k r (ws : Words k) → n ≡ i + (k + r) →
    values n i (words ws) ≡ FS.values i k r (choices k r ws)
  values-spec n i zero r ws e = refl
  values-spec n i (suc k) r (w , ws) e = cong₂ _∷_
    (cong (i +_) (trans (cong (λ m → toℕ w * m / N) (trans (cong (_∸ i) e) (NP.m+n∸m≡n i (suc (k + r)))))
                        (sym (toℕ-fromℕ< _))))
    (values-spec n (suc i) k r ws (trans e (NP.+-suc i (k + r))))

  support2-spec : ∀ k r .{{_ : NonZero (k + r)}} (ws : Words k) (p : Fin (k + r)) →
    member (toℕ p) (support2 (k + r) (words ws)) ≡ sample k r ws p
  support2-spec k r ws p = trans
    (cong (member (toℕ p)) (trans (deduplicate′-spec 0 (values (k + r) 0 (words ws)))
                                   (cong (FS.deduplicate 0) (values-spec (k + r) 0 k r ws refl))))
    (support-floyd 0 k r (choices k r ws) p)
