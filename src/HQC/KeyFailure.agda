{-# OPTIONS --safe --without-K #-}
-- Decryption failure over the whole HQC pipeline: key generation by the
-- reference rejection sampler, encryption by the reference Floyd–Lemire
-- sampler, uniform messages.
--
-- For keys (y, x), let f(y, x) = Σ_{encryption seeds} #{m : decryption fails}
-- (Seeds′ of `failing`). It respects pointwise equality of the keys (`ext`), so
-- `KeygenSampler.key-transfer` moves the average over key-generation streams
-- to uniform keys of weight ω, and `SamplerFailure.sampler-failure` bounds
-- f(y, x) for each pair of keys. Together (`key-failure`):
--   #slice² · C(t + 1, k′) · (10⁵·C(n, w))³ · Σ_{streams} f(keygen)
--     ≤ N^F · Σ_{|y| = |x| = ω} (a·N_w^w)³ · C(n_RS, k′) · 256^(k − k′) · Q(y, x)
-- whenever Q(y, x) bounds the joint block-failure moment
-- Σ_{weight-w triples} Π_{j ∈ S} #Fⱼ(noise) for every set S of k′ RS positions.
-- Dividing by the numbers of streams, seeds and messages:
--   C(t + 1, k′) · Pr_{keygen, encryption, m}[fail]
--     ≤ (a/10⁵)³ · C(n_RS, k′) · E_{uniform y, x}[max_S E_uniform[Π_{j ∈ S} F̄ⱼ]].
-- Key-generation streams that run out of fuel count as no failure; their
-- probability is bounded separately (`KeygenSampler.hqc1/3/5-fuel`).
-- Assumptions: XOF output uniform and independent; message uniform and
-- independent of the coins; h fixed (any h).
module HQC.KeyFailure where

open import HQC.Byte using (Byte; 0𝔽; 1𝔽)
open import HQC.Field using (Distinct)
import HQC.ReedSolomon as RS
import HQC.ReedMuller as RM
import HQC.SyndromeDecoder as S
import HQC.OuterGuarantees as OG
import HQC.Radius as Radius
import HQC.EncryptionEvents as EE
import HQC.SamplerFailure as SF
import HQC.KeygenSampler as KS
open import HQC.Sampler using (word; Upper)
open import HQC.EncryptionSampler using (cube; Seeds; Seeds-cong; Triple)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _∸_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base as V using (Vec; lookup)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≗_; refl; cong; trans; sym)
import Probability.FactorialMoments NP.+-*-commutativeSemiring as FM
open import Probability.Counting using (E)
open import Probability.FixedWeight using (Vector; choose; cons)
open import Probability.RejectionSampling using (ind)
open import Probability.RejectionLaw using (Σw-scale)
import Probability.WordSums as W

private
  re₁ : ∀ p c₁ c₂ s → p * (c₁ * (c₂ * s)) ≡ c₁ * (c₂ * (p * s))
  re₁ = solve-∀
  re₂ : ∀ c₁ c₂ M X → c₁ * (c₂ * (M * X)) ≡ M * (c₁ * (c₂ * X))
  re₂ = solve-∀
  re₃ : ∀ c₁ c₂ o f → c₁ * (c₂ * (o * f)) ≡ o * (c₁ * (c₂ * f))
  re₃ = solve-∀

  Σw-mono : ∀ {n} {f g : Vector n → ℕ} → (∀ v → f v ≤ g v) → W.sum f ≤ W.sum g
  Σw-mono {zero} le = le _
  Σw-mono {suc n} le = NP.+-mono-≤ (Σw-mono (λ v → le (cons false v))) (Σw-mono (λ v → le (cons true v)))

  -- The arithmetic, over variables only.
  assemble : ∀ {n} (p c₁ c₂ s M : ℕ) (o f b : Vector n → Vector n → ℕ) →
    p * s ≤ M * W.sum (λ y → W.sum (λ x → o y x * f y x)) →
    (∀ y x → c₁ * (c₂ * f y x) ≤ b y x) →
    p * (c₁ * (c₂ * s)) ≤ M * W.sum (λ y → W.sum (λ x → o y x * b y x))
  assemble {n} p c₁ c₂ s M o f b transfer each = begin
    p * (c₁ * (c₂ * s))                          ≡⟨ re₁ p c₁ c₂ s ⟩
    c₁ * (c₂ * (p * s))                          ≤⟨ NP.*-monoʳ-≤ c₁ (NP.*-monoʳ-≤ c₂ transfer) ⟩
    c₁ * (c₂ * (M * Σ₂ (λ y x → o y x * f y x))) ≡⟨ re₂ c₁ c₂ M (Σ₂ (λ y x → o y x * f y x)) ⟩
    M * (c₁ * (c₂ * Σ₂ (λ y x → o y x * f y x))) ≡⟨ cong (M *_) inside ⟩
    M * Σ₂ (λ y x → o y x * (c₁ * (c₂ * f y x))) ≤⟨ NP.*-monoʳ-≤ M (Σw-mono (λ y → Σw-mono (λ x → NP.*-monoʳ-≤ (o y x) (each y x)))) ⟩
    M * Σ₂ b′ ∎
    where
    open NP.≤-Reasoning
    Σ₂ : (Vector n → Vector n → ℕ) → ℕ
    Σ₂ g = W.sum (λ y → W.sum (λ x → g y x))
    b′ = λ y x → o y x * b y x
    scale : ∀ c (g : Vector n → Vector n → ℕ) → c * Σ₂ g ≡ Σ₂ (λ y x → c * g y x)
    scale c g = trans (sym (Σw-scale {n} c (λ y → W.sum (g y)))) (W.sum-cong (λ y → sym (Σw-scale {n} c (g y))))
    inside : c₁ * (c₂ * Σ₂ (λ y x → o y x * f y x)) ≡ Σ₂ (λ y x → o y x * (c₁ * (c₂ * f y x)))
    inside = trans (cong (c₁ *_) (scale c₂ _)) (trans (scale c₁ _)
               (W.sum-cong (λ y → W.sum-cong (λ x → re₃ c₁ c₂ (o y x) (f y x)))))

-- Seeds′ is Seeds behind an opaque wrapper (`Seeds′-def`). Unifying Seeds
-- applied to a concrete summand evaluates the sum over all seed triples; the
-- wrapper keeps those terms stuck.
opaque
  Seeds′ : ∀ w r → (Triple w r → ℕ) → ℕ
  Seeds′ = Seeds

  Seeds′-def : ∀ w r f → Seeds′ w r f ≡ Seeds w r f
  Seeds′-def w r f = refl

  Seeds′-cong : ∀ w r {f g : Triple w r → ℕ} → (∀ p → f p ≡ g p) → Seeds′ w r f ≡ Seeds′ w r g
  Seeds′-cong w r eq = Seeds-cong w r eq

module Family (d : ℕ) (toSymbol : Byte → RM.Symbol d) (fromSymbol : RM.Symbol d → Byte)
              (section : ∀ b → fromSymbol (toSymbol b) ≡ b)
              (offset : Vec Bool d → Fin (Radius.size d 1)) (l k copies : ℕ) where
  open OG.Family d toSymbol fromSymbol section offset l k copies using (t; module WithCode)
  open S.Code t k using (roots) renaming (n to nRS)

  module Code (g : Vec Byte (t + t)) (root : ∀ j → RS.eval (g V.∷ʳ 1𝔽) (lookup roots j) ≡ 0𝔽)
              (ds : Distinct (S.powers nRS 1𝔽)) (nz : ∀ i → lookup (S.powers nRS 1𝔽) i P.≢ 0𝔽) where
    open WithCode g root ds nz using (module Codec)
    module K = SF.Family.Code d toSymbol fromSymbol section offset l k copies g root ds nz

    -- Ring length suc (w′ + r); key generation: k₀ accepted candidates per
    -- position below T = k₀·n, R rejected ones, keys of weight ω.
    module Pipeline (w′ r : ℕ) (keep : Codec.Index → Fin (suc (w′ + r))) (h : Vector (suc (w′ + r)))
                    (k₀ T R ω : ℕ) (exact : T ≡ k₀ * suc (w′ + r)) where
      module C = KS.Candidates (suc (w′ + r)) k₀ T R exact

      -- Failing (seed, message) pairs for keys (y, x):
      -- Seeds′ (suc w′) r (failing x y).
      failing-cong : ∀ {x x′ y y′} → x ≗ x′ → y ≗ y′ → ∀ p →
        K.Keys.failing w′ r keep h x y p ≡ K.Keys.failing w′ r keep h x′ y′ p
      failing-cong {x} {x′} {y} {y′} px py ((r₁ , r₂) , e) =
        trans (K.Keys.decrypt-noise w′ r keep h x y ((r₁ , r₂) , e))
          (trans (K.Keys.G-cong w′ r keep h x y (EE.noise-cong-keys w′ r keep r₁ r₂ e px py))
                 (sym (K.Keys.decrypt-noise w′ r keep h x′ y′ ((r₁ , r₂) , e))))

      ext : C.L.Extensional₂ (λ y x → Seeds′ (suc w′) r (K.Keys.failing w′ r keep h x y))
      ext = (λ x {y} {y′} py → Seeds′-cong (suc w′) r {K.Keys.failing w′ r keep h x y} {K.Keys.failing w′ r keep h x y′} (failing-cong {x} {x} {y} {y′} (λ _ → refl) py))
          , (λ y {x} {x′} px → Seeds′-cong (suc w′) r {K.Keys.failing w′ r keep h x y} {K.Keys.failing w′ r keep h x′ y} (failing-cong {x} {x′} {y} {y} px (λ _ → refl)))

      key-failure : ∀ F a → Upper (suc w′) r a → ∀ k′ → k′ ≤ k → (Q : Vector (suc (w′ + r)) → Vector (suc (w′ + r)) → ℕ) →
        (∀ y x s → FM.count s ≡ k′ → E (K.Keys.weights w′ r keep h x y) (K.Keys.joint w′ r keep h x y s) ≤ Q y x) →
        C.L.pairs ω ω * (choose (suc t) k′ * (cube (100000 * choose (suc w′ + r) (suc w′))
            * C.ΣV F (λ ws → C.L.value (λ y x → Seeds′ (suc w′) r (K.Keys.failing w′ r keep h x y)) (C.keygen F ω ws))))
          ≤ C.N ^ F * W.sum (λ y → W.sum (λ x → ind (C.L.ok ω ω y x)
              * (cube (a * word ^ suc w′) * (choose nRS k′ * (256 ^ (k ∸ k′) * Q y x)))))
      key-failure F a up k′ k′≤k Q bound =
        assemble (C.L.pairs ω ω) (choose (suc t) k′) (cube (100000 * choose (suc w′ + r) (suc w′)))
          (C.ΣV F (λ ws → C.L.value (λ y x → Seeds′ (suc w′) r (K.Keys.failing w′ r keep h x y)) (C.keygen F ω ws))) (C.N ^ F)
          (λ y x → ind (C.L.ok ω ω y x)) (λ y x → Seeds′ (suc w′) r (K.Keys.failing w′ r keep h x y))
          (λ y x → cube (a * word ^ suc w′) * (choose nRS k′ * (256 ^ (k ∸ k′) * Q y x)))
          (C.key-transfer F ω (λ y x → Seeds′ (suc w′) r (K.Keys.failing w′ r keep h x y)) ext)
          (λ y x → P.subst (λ z → choose (suc t) k′ * (cube (100000 * choose (suc w′ + r) (suc w′)) * z)
                                   ≤ cube (a * word ^ suc w′) * (choose nRS k′ * (256 ^ (k ∸ k′) * Q y x)))
                     (sym (Seeds′-def (suc w′) r (K.Keys.failing w′ r keep h x y)))
                     (K.Keys.sampler-failure w′ r keep h x y a up k′ k′≤k (Q y x) (bound y x)))
