{-# OPTIONS --safe --cubical-compatible #-}
module HQC.ReedMuller where

open import Data.Bool.Base using (Bool; true; false; not; T)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _≤ᵇ_)
import Data.Nat.Properties as N
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Vec.Base using (Vec; []; _∷_; replicate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong₂; subst; sym)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Data.Unit.Base using (tt)

-- At a split the head bit is the most significant coordinate.
data Cube (A : Set) : ℕ → Set where
  leaf : A → Cube A 0
  fork : ∀ {d} → Cube A d → Cube A d → Cube A (suc d)

at : ∀ {d A} → Cube A d → Vec Bool d → A
at (leaf a) [] = a
at (fork l r) (false ∷ s) = at l s
at (fork l r) (true  ∷ s) = at r s

zip : ∀ {d A B C} → (A → B → C) → Cube A d → Cube B d → Cube C d
zip f (leaf x) (leaf y) = leaf (f x y)
zip f (fork l r) (fork l′ r′) = fork (zip f l l′) (zip f r r′)

at-zip : ∀ {d A B C} (f : A → B → C) (u : Cube A d) (v : Cube B d) s →
         at (zip f u v) s ≡ f (at u s) (at v s)
at-zip f (leaf x) (leaf y) [] = refl
at-zip f (fork l r) (fork l′ r′) (false ∷ s) = at-zip f l l′ s
at-zip f (fork l r) (fork l′ r′) (true  ∷ s) = at-zip f r r′ s

Symbol : ℕ → Set
Symbol d = Vec Bool d × Bool

phase : Bool → Bool → Bool
phase false b = b
phase true  b = not b

-- The leaf lists all received copies of one coordinate.
Block : ℕ → ℕ → Set
Block d copies = Cube (Vec Bool copies) d

encode : ∀ {d} (copies : ℕ) → Symbol d → Block d copies
encode r ([] , c) = leaf (replicate r c)
encode r (h ∷ s , c) = fork (encode r (s , c)) (encode r (s , phase h c))

miss : Bool → Bool → ℕ
miss false false = 0
miss true  true  = 0
miss false true  = 1
miss true  false = 1

errors : ∀ {r} → Vec Bool r → Bool → ℕ
errors [] c = 0
errors (a ∷ as) c = miss a c + errors as c

-- Literal Hamming distance to the candidate's repeated affine truth table.
distance : ∀ {d r} → Block d r → Symbol d → ℕ
distance (leaf as) ([] , c) = errors as c
distance (fork l r) (h ∷ s , c) = distance l (s , c) + distance r (s , phase h c)

-- Both costs are stored at every frequency.
-- Each butterfly adds child costs, swapping the right costs for high slope 1.
Costs = ℕ × ℕ

cost : Costs → Bool → ℕ
cost a false = proj₁ a
cost a true  = proj₂ a
combine : Bool → Costs → Costs → Costs
combine h a b = (cost a false + cost b (phase h false)) , (cost a true + cost b (phase h true))

combine-cost : ∀ h a b c → cost (combine h a b) c ≡ cost a c + cost b (phase h c)
combine-cost h a b false = refl
combine-cost h a b true = refl

stage : ∀ {d} → Cube Costs d → Cube Costs d → Cube Costs (suc d)
stage a b = fork (zip (combine false) a b) (zip (combine true) a b)

spectrum : ∀ {d r} → Block d r → Cube Costs d
spectrum (leaf as) = leaf (errors as false , errors as true)
spectrum (fork l r) = stage (spectrum l) (spectrum r)

score : ∀ {d} → Cube Costs d → Symbol d → ℕ
score t (s , c) = cost (at t s) c

spectrum-distance : ∀ {d r} (w : Block d r) m → score (spectrum w) m ≡ distance w m
spectrum-distance (leaf as) ([] , false) = refl
spectrum-distance (leaf as) ([] , true) = refl
spectrum-distance (fork l r) (false ∷ s , c)
  rewrite at-zip (combine false) (spectrum l) (spectrum r) s =
  trans (combine-cost false (at (spectrum l) s) (at (spectrum r) s) c)
    (cong₂ _+_ (spectrum-distance l (s , c)) (spectrum-distance r (s , c)))
spectrum-distance (fork l r) (true ∷ s , c)
  rewrite at-zip (combine true) (spectrum l) (spectrum r) s =
  trans (combine-cost true (at (spectrum l) s) (at (spectrum r) s) c)
    (cong₂ _+_ (spectrum-distance l (s , c)) (spectrum-distance r (s , not c)))

-- Tie-breaking visits lower slopes first, then prefers a zero constant.
Minimum : ∀ {d} → Cube Costs d → Set
Minimum {d} t = Σ (Symbol d) (λ best → ∀ m → score t best ≤ score t m)

private
  le? : ∀ m n → Dec (m ≤ n)
  le? m n with m ≤ᵇ n in eq
  ... | true  = yes (N.≤ᵇ⇒≤ m n (subst T (sym eq) tt))
  ... | false = no (λ p → subst T eq (N.≤⇒≤ᵇ p))

minimum : ∀ {d} (t : Cube Costs d) → Minimum t
minimum (leaf a) with le? (cost a false) (cost a true)
... | yes le = ([] , false) , λ { ([] , false) → N.≤-refl ; ([] , true) → le }
... | no  gt = ([] , true) , λ { ([] , false) → N.≰⇒≥ gt ; ([] , true) → N.≤-refl }
minimum (fork l r) with minimum l | minimum r
... | (s , b) , left | (t , c) , right with le? (score l (s , b)) (score r (t , c))
...   | yes le = (false ∷ s , b) , λ
        { (false ∷ u , a) → left (u , a) ; (true ∷ u , a) → N.≤-trans le (right (u , a)) }
...   | no gt = (true ∷ t , c) , λ
        { (false ∷ u , a) → N.≤-trans (N.≰⇒≥ gt) (left (u , a)) ; (true ∷ u , a) → right (u , a) }

decode : ∀ {d r} → Block d r → Symbol d
decode w = proj₁ (minimum (spectrum w))

nearest : ∀ {d r} (w : Block d r) m → distance w (decode w) ≤ distance w m
nearest w m = subst₂≤ (spectrum-distance w (decode w)) (spectrum-distance w m)
                      (proj₂ (minimum (spectrum w)) m)
  where
  subst₂≤ : ∀ {a b c d} → a ≡ b → c ≡ d → a ≤ c → b ≤ d
  subst₂≤ refl refl p = p

------------------------------------------------------------------------
-- The tie rule: `decode` returns the least nearest symbol in the
-- lexicographic order on (slope bits, constant), false before true.

before : ∀ {d} → Symbol d → Symbol d → Bool
before ([] , false) ([] , c) = c
before ([] , true) ([] , c) = false
before (false ∷ s , b) (false ∷ u , c) = before (s , b) (u , c)
before (false ∷ s , b) (true ∷ u , c) = true
before (true ∷ s , b) (false ∷ u , c) = false
before (true ∷ s , b) (true ∷ u , c) = before (s , b) (u , c)

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (cong)

private
  least : ∀ {d} (t : Cube Costs d) m → score t m ≡ score t (proj₁ (minimum t)) →
    m ≡ proj₁ (minimum t) ⊎ before (proj₁ (minimum t)) m ≡ true
  least (leaf a) m eq with le? (cost a false) (cost a true)
  least (leaf a) ([] , false) eq | yes le = inj₁ refl
  least (leaf a) ([] , true) eq | yes le = inj₂ refl
  least (leaf a) ([] , false) eq | no gt = ⊥-elim (gt (subst (_≤ cost a true) (sym eq) N.≤-refl))
  least (leaf a) ([] , true) eq | no gt = inj₁ refl
  least (fork l r) m eq with minimum l | least l | minimum r | least r
  ... | (s , b) , left | ihl | (t , c) , right | ihr with le? (score l (s , b)) (score r (t , c))
  least (fork l r) (false ∷ u , a) eq | (s , b) , left | ihl | (t , c) , right | ihr | yes le with ihl (u , a) eq
  ... | inj₁ refl = inj₁ refl
  ... | inj₂ lt = inj₂ lt
  least (fork l r) (true ∷ u , a) eq | (s , b) , left | ihl | (t , c) , right | ihr | yes le = inj₂ refl
  least (fork l r) (false ∷ u , a) eq | (s , b) , left | ihl | (t , c) , right | ihr | no gt =
    ⊥-elim (gt (subst (score l (s , b) ≤_) eq (left (u , a))))
  least (fork l r) (true ∷ u , a) eq | (s , b) , left | ihl | (t , c) , right | ihr | no gt with ihr (u , a) eq
  ... | inj₁ refl = inj₁ refl
  ... | inj₂ lt = inj₂ lt

-- Every other nearest symbol comes after the decoded one.
decode-least : ∀ {d r} (w : Block d r) m → distance w m ≡ distance w (decode w) →
  m ≡ decode w ⊎ before (decode w) m ≡ true
decode-least w m eq = least (spectrum w) m
  (trans (spectrum-distance w m) (trans eq (sym (spectrum-distance w (decode w)))))
