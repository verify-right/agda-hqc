{-# OPTIONS --safe --without-K #-}
-- The three fixed-weight samples of HQC encryption (r₁, r₂, e), drawn
-- with SampleFixedWeightVect, against three independent uniform samples.
--
-- For weight w, length n = w + r, word size N = 2³², and a certificate
-- `Sampler.Upper w r a` (10⁵·Π τ·Π M ≤ a·N^w), every event E on triples
-- of words satisfies (`encryption-transfer`)
--   (10⁵·C(n, w))³ · #{seed triples s : E(sample s)} ≤ (a·N^w)³ · #{weight-w triples in E},
-- that is, Pr_sampler[E] ≤ (a/10⁵)³ · Pr_uniform[E]. With the
-- certificates of `HQC.Sampler`, the factor is 1.00016³, 1.00048³ and
-- 1.00102³ for HQC-1, -3 and -5. The event may be any decidable property
-- of the three samples, for instance "decryption fails" for fixed keys
-- and message, or a block-competitor event of `OuterGuarantees`. More
-- generally, every nonnegative g on triples satisfies (`function-transfer`)
--   (10⁵·C(n, w))³ · Σ_{seed triples} g(sample) ≤ (a·N^w)³ · Σ_{weight-w triples} g,
-- that is, E_sampler[g] ≤ (a/10⁵)³ · E_uniform[g]; the event bound is the
-- case g = [E].
module HQC.EncryptionSampler where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _≡ᵇ_; _!; _^_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Probability.FixedWeight using (Vector; weight; total; total-cong; count; count-total; choose)
open import Probability.ListTotals using (total-scale)
open import Probability.Counting using (indicator)
open import Probability.Floyd using (product)
open import Probability.SamplerTransfer using (module FloydTriple; Summation; Σ; Respects; elements; choose-falling)
open import HQC.Sampler using (word; Upper; falling; τ)

cube : ℕ → ℕ
cube x = x * (x * x)

private
  cube-mono : ∀ {x y} → x ≤ y → cube x ≤ cube y
  cube-mono le = NP.*-mono-≤ le (NP.*-mono-≤ le le)

  ind-if : ∀ b → indicator b ≡ (if b then 1 else 0)
  ind-if false = refl
  ind-if true = refl

  indicator-∧ : ∀ a b → indicator (a ∧ b) ≡ indicator a * indicator b
  indicator-∧ false b = refl
  indicator-∧ true b = sym (NP.+-identityʳ _)

module _ (w r : ℕ) where
  open FloydTriple word w r using (u; E3; S3; draw; triple)

  Triple : Set
  Triple = (Vector (w + r) × Vector (w + r)) × Vector (w + r)

  shells : Triple → Bool
  shells ((a , b) , c) = ((weight a ≡ᵇ w) ∧ (weight b ≡ᵇ w)) ∧ (weight c ≡ᵇ w)

  private
    c : ℕ
    c = product τ w r * w !

    u≡ : ∀ S → u S ≡ c * indicator (weight S ≡ᵇ w)
    u≡ S = shuffle (product τ w r) (indicator (weight S ≡ᵇ w)) (w !)
      where
      shuffle : ∀ p i f → p * (i * f) ≡ (p * f) * i
      shuffle = solve-∀

    point : ∀ (E : Triple → Bool) p →
      ((u (proj₁ (proj₁ p)) * u (proj₂ (proj₁ p))) * u (proj₂ p)) * indicator (E p) ≡ cube c * indicator (shells p ∧ E p)
    point E ((a , b) , d) =
      trans (cong₂ (λ x y → x * y) (cong₂ _*_ (cong₂ _*_ (u≡ a) (u≡ b)) (u≡ d)) refl)
      (trans (regroup c (indicator (weight a ≡ᵇ w)) (indicator (weight b ≡ᵇ w)) (indicator (weight d ≡ᵇ w)) (indicator (E ((a , b) , d))))
             (cong (cube c *_) (sym (trans (indicator-∧ (((weight a ≡ᵇ w) ∧ (weight b ≡ᵇ w)) ∧ (weight d ≡ᵇ w)) _)
               (cong (_* indicator (E ((a , b) , d))) (trans (indicator-∧ ((weight a ≡ᵇ w) ∧ (weight b ≡ᵇ w)) _)
                 (cong (_* indicator (weight d ≡ᵇ w)) (indicator-∧ (weight a ≡ᵇ w) (weight b ≡ᵇ w)))))))))
      where
      regroup : ∀ c x y z e → ((c * x) * (c * y)) * (c * z) * e ≡ (c * (c * c)) * (((x * y) * z) * e)
      regroup = solve-∀

  -- #{seed triples in E} ≤ (Π τ·w!)³ · #{weight-w triples in E}.
  seed-count : ∀ (E : Triple → Bool) → Respects E3 (λ p → indicator (E p)) →
    Σ S3 (λ s → indicator (E (draw s))) ≤ cube c * count (λ p → shells p ∧ E p) (elements E3)
  seed-count E resp = subst (Σ S3 (λ s → indicator (E (draw s))) ≤_)
    (trans (total-cong (point E) (elements E3))
      (trans (total-scale (cube c) _ (elements E3)) (cong (cube c *_) (trans (total-cong (λ p → ind-if (shells p ∧ E p)) (elements E3)) (sym (count-total _ (elements E3)))))))
    (triple (λ p → indicator (E p)) resp)

  private
    point-g : ∀ (g : Triple → ℕ) p →
      ((u (proj₁ (proj₁ p)) * u (proj₂ (proj₁ p))) * u (proj₂ p)) * g p ≡ cube c * (indicator (shells p) * g p)
    point-g g ((a , b) , d) =
      trans (cong (_* g ((a , b) , d)) (cong₂ _*_ (cong₂ _*_ (u≡ a) (u≡ b)) (u≡ d)))
      (trans (regroup c (ind a) (ind b) (ind d) (g ((a , b) , d)))
             (cong (λ x → cube c * (x * g ((a , b) , d)))
               (sym (trans (indicator-∧ ((weight a ≡ᵇ w) ∧ (weight b ≡ᵇ w)) (weight d ≡ᵇ w))
                 (cong (_* ind d) (indicator-∧ (weight a ≡ᵇ w) (weight b ≡ᵇ w)))))))
      where
      ind : Vector (w + r) → ℕ
      ind x = indicator (weight x ≡ᵇ w)
      regroup : ∀ c x y z e → ((c * x) * (c * y)) * (c * z) * e ≡ (c * (c * c)) * (((x * y) * z) * e)
      regroup = solve-∀

  -- Σ_{seed triples} g(sample) ≤ (Π τ·w!)³ · Σ_{weight-w triples} g, for g ≥ 0.
  seed-sum : ∀ (g : Triple → ℕ) → Respects E3 g →
    Σ S3 (λ s → g (draw s)) ≤ cube c * total (λ p → indicator (shells p) * g p) (elements E3)
  seed-sum g resp = subst (Σ S3 (λ s → g (draw s)) ≤_)
    (trans (total-cong (point-g g) (elements E3)) (total-scale (cube c) _ (elements E3)))
    (triple g resp)

  -- (10⁵·C(n, w))³ · Σ_{seed triples} g(sample) ≤ (a·N^w)³ · Σ_{weight-w triples} g.
  -- Σ over all seed triples of g(sample).
  Seeds : (Triple → ℕ) → ℕ
  Seeds g = Σ S3 (λ s → g (draw s))

  -- Proved for variable summands; use it instead of Σ-cong on concrete ones,
  -- whose unification would evaluate the sum over seeds.
  Seeds-cong : ∀ {f g : Triple → ℕ} → (∀ p → f p ≡ g p) → Seeds f ≡ Seeds g
  Seeds-cong eq = Summation.Σ-cong S3 (λ s → eq (draw s))

  Transfers : ℕ → (Triple → ℕ) → Set
  Transfers a g = cube (100000 * choose (w + r) w) * Seeds g
      ≤ cube (a * word ^ w) * total (λ p → indicator (shells p) * g p) (elements E3)

  function-transfer : ∀ a → Upper w r a → ∀ (g : Triple → ℕ) → Respects E3 g → Transfers a g
  function-transfer a up g resp =
    NP.≤-trans (NP.*-monoʳ-≤ X (seed-sum g resp))
    (NP.≤-trans (NP.≤-reflexive (trans (sym (NP.*-assoc X (cube c) K))
                   (cong (_* K) (trans (sym (cubes (100000 * choose (w + r) w) c)) (cong cube (sym factor))))))
                (NP.*-monoˡ-≤ K (cube-mono up)))
    where
    X K : ℕ
    X = cube (100000 * choose (w + r) w)
    K = total (λ p → indicator (shells p) * g p) (elements E3)
    -- 10⁵·Π τ·Π M = 10⁵·C(n, w)·(Π τ·w!).
    factor : 100000 * (product τ w r * falling w r) ≡ (100000 * choose (w + r) w) * c
    factor = trans (cong (λ m → 100000 * (product τ w r * m)) (sym (choose-falling w r)))
      (shuffle 100000 (product τ w r) (choose (w + r) w) (w !))
      where
      shuffle : ∀ k p C f → k * (p * (C * f)) ≡ (k * C) * (p * f)
      shuffle = solve-∀
    cubes : ∀ x y → (x * y) * ((x * y) * (x * y)) ≡ (x * (x * x)) * (y * (y * y))
    cubes = solve-∀

  -- (10⁵·C(n, w))³ · #{seed triples in E} ≤ (a·N^w)³ · #{weight-w triples in E}.
  Transferred : ℕ → (Triple → Bool) → Set
  Transferred a E = cube (100000 * choose (w + r) w) * Σ S3 (λ s → indicator (E (draw s)))
      ≤ cube (a * word ^ w) * count (λ p → shells p ∧ E p) (elements E3)

  encryption-transfer : ∀ a → Upper w r a → ∀ (E : Triple → Bool) → Respects E3 (λ p → indicator (E p)) → Transferred a E
  encryption-transfer a up E resp = subst (λ K → cube (100000 * choose (w + r) w) * Σ S3 (λ s → indicator (E (draw s))) ≤ cube (a * word ^ w) * K)
    (trans (total-cong (λ p → trans (sym (indicator-∧ (shells p) (E p))) (ind-if (shells p ∧ E p))) (elements E3)) (sym (count-total _ (elements E3))))
    (function-transfer a up (λ p → indicator (E p)) resp)

-- HQC v5.1: ω_r = ω_e and n = ω_r + r.
open import HQC.Sampler using (hqc1-ωr; hqc3-ωr; hqc5-ωr)

hqc1 = encryption-transfer 76 17593 100016 (proj₁ hqc1-ωr)
hqc3 = encryption-transfer 114 35737 100048 (proj₁ hqc3-ωr)
hqc5 = encryption-transfer 150 57487 100102 (proj₁ hqc5-ωr)
