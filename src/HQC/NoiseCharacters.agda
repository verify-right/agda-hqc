{-# OPTIONS --safe --without-K #-}
-- Exact joint characters and joint laws of the HQC decryption noise for
-- fixed keys.
--
-- For keys x, y and decoder coordinates keep : Fin m → Fin n, the noise
--   Z = project(r₂·x ⊕ y·r₁ ⊕ e)            (`PKE.Core.noise`)
-- is Z = X r₂ ⊕ Y r₁ ⊕ E e, with Xᵢⱼ = x(keep i − j), Yᵢⱼ = y(keep i − j)
-- and Eᵢ = δ_{keep i} (`noise-matrix`). With r₂, r₁, e independent and
-- uniform of weights k₂, k₁, kₑ, `Coding.SourceCharacters` gives, for any
-- offset c and any mask M ∈ 𝔽₂ᵐ (`noise-character`),
--   Σ_{r₂, r₁, e} (−1)^(M·(c ⊕ Z))
--     = (−1)^(M·c) · K_{k₂}(|XᵀM|; n) · K_{k₁}(|YᵀM|; n) · K_{kₑ}(|EᵀM|; n),
-- and, for every target z ∈ 𝔽₂ᵐ (`noise-law`),
--   2ᵐ · #{(r₂, r₁, e) : c ⊕ Z = z}
--     = Σ_u (−1)^(u·(c ⊕ z)) · K_{k₂}(|Xᵀu|; n) · K_{k₁}(|Yᵀu|; n) · K_{kₑ}(|Eᵀu|; n).
-- Here |XᵀM| = |⊕_{i ∈ M} x∘σ_{keep i}|: the weight of a sum of
-- rotations of x. These are fixed-key statements: the keys enter only
-- through those weights. Taking m small and keep a selection of decoder
-- coordinates gives exact joint laws of any few noise coordinates.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
module HQC.NoiseCharacters (predN : ℕ) {m : ℕ} (keep : Fin m → Fin (suc predN)) where

open import Data.Bool.Base using (if_then_else_)
import Data.Bool.Properties as BP
open import Data.Nat.Base using (_≡ᵇ_; _^_)
open import Data.Integer.Base as ℤ using (ℤ; +_; 0ℤ; 1ℤ; _*_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂)
import Coding.Binary
open Coding.Binary using (Word; Matrix; R; dot; apply; _⊞_; _xor_; dot-cong; dot-unit; dot-comm)
open Coding.Binary using (module Law)
open import Coding.Krawtchouk using (total; total-cong; ε)
open import Coding.CosetEnumerator using (null)
open import Coding.SourceCharacters as SC using (Sources; source; []; kernel)
open import Algebra.FiniteSums R using (delta)
import Algebra.FiniteSums R as S
open import Probability.FixedWeight using (weight; weight-cong)
open import HQC.PKE using (module Core)
open Core predN keep using (_⋆_; noise; module Shift)
import HQC.ErrorCoordinates predN as EC

n = suc predN

-- The three linear maps.
X Y : Word n → Matrix m n
X x i j = x (Shift.shift j (keep i))
Y y i j = y (Shift.shift j (keep i))

E : Matrix m n
E i = delta (keep i)

sources : Word n → Word n → ℕ → ℕ → ℕ → Sources m
sources x y k₁ k₂ kₑ = source n (X x) k₂ (source n (Y y) k₁ (source n E kₑ []))

-- The noise is X r₂ ⊕ Y r₁ ⊕ E e.
noise-matrix : ∀ x y r₁ r₂ e i →
  noise x y r₁ r₂ e i ≡ (((apply (X x) r₂) ⊞ (apply (Y y) r₁)) ⊞ apply E e) i
noise-matrix x y r₁ r₂ e i = cong₂ _xor_
  (cong₂ _xor_ (S.sum-cong n _ _ (λ t → Law.*-comm (r₂ t) (x (Shift.shift t (keep i)))))
               (EC.product-matrix y r₁ (keep i)))
  (sym (trans (dot-comm (delta (keep i)) e) (dot-unit e (keep i))))

-- Iterated sum over weight-k₂, k₁, kₑ triples (r₂ outermost).
triples : ℕ → ℕ → ℕ → (Word n → Word n → Word n → ℤ) → ℤ
triples k₁ k₂ kₑ f =
  total n (λ r₂ → if weight r₂ ≡ᵇ k₂ then
    total n (λ r₁ → if weight r₁ ≡ᵇ k₁ then
      total n (λ e → if weight e ≡ᵇ kₑ then f r₁ r₂ e else 0ℤ) else 0ℤ) else 0ℤ)

private
  -- `SourceCharacters.sum` over `sources` is `triples`, for observables
  -- that respect pointwise equality.
  reassociate : ∀ (c a b d : Word m) i → (((c ⊞ a) ⊞ b) ⊞ d) i ≡ (c ⊞ ((a ⊞ b) ⊞ d)) i
  reassociate c a b d i = trans (Law.+-assoc (c i xor a i) (b i) (d i))
    (trans (Law.+-assoc (c i) (a i) (b i xor d i)) (cong (c i xor_) (sym (Law.+-assoc (a i) (b i) (d i)))))

  as-triples : ∀ x y k₁ k₂ kₑ (f : Word m → ℤ) → (∀ {u v} → (∀ i → u i ≡ v i) → f u ≡ f v) → ∀ c →
    SC.sum (sources x y k₁ k₂ kₑ) f c ≡ triples k₁ k₂ kₑ (λ r₁ r₂ e → f (c ⊞ noise x y r₁ r₂ e))
  as-triples x y k₁ k₂ kₑ f ext c =
    total-cong n (λ r₂ → cong (λ t → if weight r₂ ≡ᵇ k₂ then t else 0ℤ)
    (total-cong n (λ r₁ → cong (λ t → if weight r₁ ≡ᵇ k₁ then t else 0ℤ)
    (total-cong n (λ e → cong (λ t → if weight e ≡ᵇ kₑ then t else 0ℤ)
      (ext (λ i → trans (reassociate c (apply (X x) r₂) (apply (Y y) r₁) (apply E e) i) (cong (c i xor_) (sym (noise-matrix x y r₁ r₂ e i))))))))))

-- Joint characters.
noise-character : ∀ x y k₁ k₂ kₑ (c M : Word m) →
  triples k₁ k₂ kₑ (λ r₁ r₂ e → ε (dot M (c ⊞ noise x y r₁ r₂ e)))
    ≡ ε (dot M c) * (kernel M (X x) k₂ * (kernel M (Y y) k₁ * (kernel M E kₑ * 1ℤ)))
noise-character x y k₁ k₂ kₑ c M =
  trans (sym (as-triples x y k₁ k₂ kₑ (λ z → ε (dot M z)) (λ eq → cong ε (dot-cong M eq)) c))
        (SC.product-law (sources x y k₁ k₂ kₑ) c M)

-- Joint law of c ⊕ Z.
noise-law : ∀ x y k₁ k₂ kₑ (c z : Word m) →
  + (2 ^ m) * triples k₁ k₂ kₑ (λ r₁ r₂ e → if null ((c ⊞ noise x y r₁ r₂ e) ⊞ z) then 1ℤ else 0ℤ)
    ≡ total m (λ u → ε (dot u (c ⊞ z)) * (kernel u (X x) k₂ * (kernel u (Y y) k₁ * (kernel u E kₑ * 1ℤ))))
noise-law x y k₁ k₂ kₑ c z =
  trans (cong (+ (2 ^ m) *_) (sym (as-triples x y k₁ k₂ kₑ _ ext c)))
        (SC.walsh (sources x y k₁ k₂ kₑ) c z)
  where
  ext : ∀ {u v : Word m} → (∀ i → u i ≡ v i) → (if null (u ⊞ z) then 1ℤ else 0ℤ) ≡ (if null (v ⊞ z) then 1ℤ else 0ℤ)
  ext eq = cong (λ b → if b then 1ℤ else 0ℤ) (cong (_≡ᵇ 0) (weight-cong (λ i → cong (_xor z i) (eq i))))

-- Any decoder event can be evaluated from the joint noise fibres. The
-- observable f may be an indicator of several simultaneous block events.
noise-observable-walsh : ∀ x y k₁ k₂ kₑ (c : Word m) (f : Word m → ℤ) →
  + (2 ^ m) * total m (λ z → f z *
    triples k₁ k₂ kₑ (λ r₁ r₂ e → if null ((c ⊞ noise x y r₁ r₂ e) ⊞ z) then 1ℤ else 0ℤ))
  ≡ total m (λ u → total m (λ z → f z * ε (dot u (c ⊞ z))) *
      (kernel u (X x) k₂ * (kernel u (Y y) k₁ * (kernel u E kₑ * 1ℤ))))
noise-observable-walsh x y k₁ k₂ kₑ c f =
  trans (cong (+ (2 ^ m) *_) (total-cong m (λ z → cong (f z *_) (sym (as-triples x y k₁ k₂ kₑ _ (ext z) c)))))
    (SC.expectation (sources x y k₁ k₂ kₑ) c f)
  where
  ext : ∀ z {u v : Word m} → (∀ i → u i ≡ v i) →
    (if null (u ⊞ z) then 1ℤ else 0ℤ) ≡ (if null (v ⊞ z) then 1ℤ else 0ℤ)
  ext z eq = cong (λ b → if b then 1ℤ else 0ℤ)
    (cong (_≡ᵇ 0) (weight-cong (λ i → cong (_xor z i) (eq i))))

------------------------------------------------------------------------
-- Averaging over the keys.
--
-- For a key weight ω, the key transform of a coordinate map is
--   G_X(ω, k; M) = Σ_{|x| = ω} K_k(|X(x)ᵀM|; n),
-- the signed count of pairs (x, r) with |x| = ω, |r| = k by the parity
-- M·(x·r restricted to keep). Keys x and y are independent, so the
-- key-averaged character factors (`averaged-character`):
--   Σ_{|x| = ω₂, |y| = ω₁} Σ_{r₂, r₁, e} (−1)^(M·(c ⊕ Z))
--     = (−1)^(M·c) · G_X(ω₂, k₂; M) · G_Y(ω₁, k₁; M) · K_{kₑ}(|EᵀM|; n).
-- Since X(x) and Y(y) have the same form, G_X = G_Y as functions of (ω, k);
-- the factorization does not assume anything about the noise coordinates.

open import Coding.Krawtchouk using (total-scale; scale-if)
open import Data.Integer.Tactic.RingSolver using (solve-∀)

key-transform : (Word n → Matrix m n) → Word m → ℕ → ℕ → ℤ
key-transform A M ω k = total n (λ x → if weight x ≡ᵇ ω then kernel M (A x) k else 0ℤ)

averaged-character : ∀ ω₁ ω₂ k₁ k₂ kₑ (c M : Word m) →
  total n (λ x → if weight x ≡ᵇ ω₂ then
    total n (λ y → if weight y ≡ᵇ ω₁ then
      triples k₁ k₂ kₑ (λ r₁ r₂ e → ε (dot M (c ⊞ noise x y r₁ r₂ e))) else 0ℤ) else 0ℤ)
  ≡ ε (dot M c) * (key-transform X M ω₂ k₂ * (key-transform Y M ω₁ k₁ * (kernel M E kₑ * 1ℤ)))
averaged-character ω₁ ω₂ k₁ k₂ kₑ c M =
  trans (total-cong n outer) (trans (total-scale n (s * (GY * Ke)) (λ x → if weight x ≡ᵇ ω₂ then kernel M (X x) k₂ else 0ℤ)) (re s (GY) Ke (key-transform X M ω₂ k₂)))
  where
  s = ε (dot M c)
  Ke = kernel M E kₑ * 1ℤ
  GY = key-transform Y M ω₁ k₁
  re : ∀ s g e t → (s * (g * e)) * t ≡ s * (t * (g * e))
  re = solve-∀
  inner : ∀ x → total n (λ y → if weight y ≡ᵇ ω₁ then
      triples k₁ k₂ kₑ (λ r₁ r₂ e → ε (dot M (c ⊞ noise x y r₁ r₂ e))) else 0ℤ)
    ≡ (s * (kernel M (X x) k₂ * Ke)) * GY
  inner x = trans (total-cong n (λ y → trans (cong (λ t → if weight y ≡ᵇ ω₁ then t else 0ℤ)
              (trans (noise-character x y k₁ k₂ kₑ c M) (re₁ s (kernel M (X x) k₂) (kernel M (Y y) k₁) Ke)))
              (scale-if (s * (kernel M (X x) k₂ * Ke)) (weight y ≡ᵇ ω₁) _)))
            (total-scale n (s * (kernel M (X x) k₂ * Ke)) (λ y → if weight y ≡ᵇ ω₁ then kernel M (Y y) k₁ else 0ℤ))
    where
    re₁ : ∀ s a b e → s * (a * (b * e)) ≡ (s * (a * e)) * b
    re₁ = solve-∀
  outer : ∀ x → (if weight x ≡ᵇ ω₂ then
      total n (λ y → if weight y ≡ᵇ ω₁ then
        triples k₁ k₂ kₑ (λ r₁ r₂ e → ε (dot M (c ⊞ noise x y r₁ r₂ e))) else 0ℤ) else 0ℤ)
    ≡ (s * (GY * Ke)) * (if weight x ≡ᵇ ω₂ then kernel M (X x) k₂ else 0ℤ)
  outer x = trans (cong (λ t → if weight x ≡ᵇ ω₂ then t else 0ℤ) (trans (inner x) (re₂ s (kernel M (X x) k₂) Ke GY)))
              (scale-if (s * (GY * Ke)) (weight x ≡ᵇ ω₂) _)
    where
    re₂ : ∀ s a e g → (s * (a * e)) * g ≡ (s * (g * e)) * a
    re₂ = solve-∀
