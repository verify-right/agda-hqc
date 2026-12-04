{-# OPTIONS --safe --without-K #-}
-- Exact first and second moments of |x·r| for the HQC v5.1 parameter
-- sets, checked by evaluation.
--
-- For prime n = k + 2, keys x of weight a = w + 1 and r of weight b, with
-- n − a = r + 1, `Instance` restates `SecondMoment.averaged-first` and
-- `SecondMomentPrime.prime-moment` / `by-runs` with binomial
-- coefficients computed by stdlib's _C_ (k multiplications and one
-- division) instead of Pascal's rule (`FixedWeight.choose≡C`):
--
--   S₁ = Σ_{|x|=a, |r|=b} |x·r|  = n·H(a)·C(n, a),
--   2S₂ = 2·Σ |x·r|² = 2n²·H(a)·C(n, a) − n(n − 1)·Σ_{β ≤ k} H(2(β + 1))·N(a, β + 1).
--
-- The values below are these closed forms, evaluated by the type checker.
-- With M = C(n, a)·C(n, b) the number of pairs (x, r),
-- E|x·r| = S₁/M and Var|x·r| = (S₂·M − S₁²)/M².
module HQC.SecondMomentExamples where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _/_; _≡ᵇ_; _<_; s≤s)
import Data.Nat.DivMod as D
open import Data.Nat.Combinatorics using (_C_; k>n⇒nCk≡0)
open import Data.Nat.Primality using (Prime; prime?)
open import Relation.Nullary.Decidable using (from-yes)
open import Data.Bool.Base using (true; false; if_then_else_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
import Data.Nat.Properties as NP
open import Modular.Base using (modulus)
open import Probability.FixedWeight using (choose; choose≡C; upto; odd; weight; vectors; total)
open import Probability.WordMoments using (odd-count)

-- H(m) and N computed with _C_.
oddC : ℕ → ℕ → ℕ → ℕ
oddC n m b = upto (λ j → if odd j then (m C j) * ((n ∸ m) C (b ∸ j)) else 0) b

runC : ℕ → ℕ → ℕ → ℕ → ℕ
runC n w r β = (n * ((w C β) * (r C β))) / suc β

-- The run-count term N(w + 1, β + 1)·H(2(β + 1)).
runC′ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
runC′ n w r b β = oddC n (2 * suc β) b * runC n w r β

private
  -- Σ_{j ≤ w + m} g j = Σ_{j ≤ w} g j when g vanishes above w.
  truncate : ∀ (g : ℕ → ℕ) w m → (∀ j → w < j → g j ≡ 0) → upto g (w + m) ≡ upto g w
  truncate g w zero z = cong (upto g) (NP.+-identityʳ w)
  truncate g w (suc m) z = trans (cong (upto g) (NP.+-suc w m))
    (trans (cong₂ _+_ (truncate g w m z) (z (suc (w + m)) (s≤s (NP.m≤m+n w m)))) (NP.+-identityʳ _))

  upto-cong : ∀ {g h : ℕ → ℕ} → (∀ j → g j ≡ h j) → ∀ b → upto g b ≡ upto h b
  upto-cong e zero = e 0
  upto-cong e (suc b) = cong₂ _+_ (upto-cong e b) (e (suc b))

odd-count≡ : ∀ n m b → odd-count n m b ≡ oddC n m b
odd-count≡ n m b = upto-cong term b
  where
  term : ∀ j → (if odd j then choose m j * choose (n ∸ m) (b ∸ j) else 0) ≡ (if odd j then (m C j) * ((n ∸ m) C (b ∸ j)) else 0)
  term j with odd j
  ... | true = trans (cong (_* choose (n ∸ m) (b ∸ j)) (choose≡C m j)) (cong ((m C j) *_) (choose≡C (n ∸ m) (b ∸ j)))
  ... | false = refl

module Instance (k w r b : ℕ) (prime : Prime (modulus k)) (e : k ≡ w + r) where
  open import HQC.SecondMoment (suc k) using (square-sum; weight-sum′; averaged-first)
  open import HQC.SecondMomentPrime k prime using (prime-moment; run-term; by-runs; run-law)

  n a : ℕ
  n = suc (suc k)
  a = suc w

  -- Σ_{|x|=a} H(2·runs(x)) by _C_, summed over β ≤ w only: C(w, β) = 0 for β > w.
  run-sum : run-term a b ≡ upto (runC′ n w r b) w
  run-sum = trans (by-runs w r b e) (trans (upto-cong (λ β → cong₂ _*_ (odd-count≡ n (2 * suc β) b)
    (cong (λ c → c / suc β) (cong (n *_) (cong₂ _*_ (choose≡C w β) (choose≡C r β))))) (suc k))
    (trans (cong (upto (runC′ n w r b)) (trans (cong suc e) (sym (NP.+-suc w r)))) (truncate (runC′ n w r b) w (suc r) vanish)))
    where
    -- C(w, β) = 0 for β > w.
    vanish : ∀ β → w < β → runC′ n w r b β ≡ 0
    vanish β w<β = trans (cong (λ c → oddC n (2 * suc β) b * ((n * (c * (r C β))) / suc β)) (k>n⇒nCk≡0 w<β))
      (trans (cong (λ c → oddC n (2 * suc β) b * (c / suc β)) (NP.*-zeroʳ n))
        (trans (cong (oddC n (2 * suc β) b *_) (D.0/n≡0 (suc β))) (NP.*-zeroʳ (oddC n (2 * suc β) b))))

  -- S₁ and S₂ are abstract: unfolding them outside this block would let
  -- the type checker try to evaluate sums over all 2ⁿ words.
  abstract
    S₁ S₂ : ℕ
    S₁ = total (λ x → if weight x ≡ᵇ a then weight-sum′ x b else 0) (vectors n)
    S₂ = total (λ x → if weight x ≡ᵇ a then square-sum x b else 0) (vectors n)

    first : S₁ ≡ n * oddC n a b * (n C a)
    first = trans (averaged-first a b) (cong₂ (λ h c → n * h * c) (odd-count≡ n a b) (choose≡C n a))

    second : 2 * S₂ ≡ 2 * (n * (n * oddC n a b)) * (n C a) ∸ n * (suc k * upto (runC′ n w r b) w)
    second = trans (sym (NP.m+n∸n≡m (2 * S₂) (n * (suc k * run-term a b))))
      (cong₂ _∸_ (trans (prime-moment a b) (cong₂ (λ h c → 2 * (n * (n * h)) * c) (odd-count≡ n a b) (choose≡C n a)))
                 (cong (λ t → n * (suc k * t)) run-sum))


-- HQC-1: n = 17669, |x| = 67, |r| = 76. E|x·r| = 3893.3297, Var|x·r| = 1403.2861.
module HQC-1 = Instance 17667 66 17601 76 (from-yes (prime? 17669)) refl

hqc-1-first : HQC-1.S₁ ≡ 954319370833512653445166072354206401222662929779307758460458921874675430730219714555445389993492465425200313351863813216663735908289389003757712787313768177302275370092374853983491891388629420021912156893236093567953264441639116303164786965746620227967638823609240077548429554559069866825360138284293190397714513804310470383245908812215999882776871180217644141633616291146371261795745913999329501829337600
hqc-1-first = trans HQC-1.first refl

hqc-1-second : 2 * HQC-1.S₂ ≡ 7431647753532982049942190906328222065992661705915282335423094649325015488742738633071449325391227002309613424041247548370147737171075733337921452454686036396714584047300844492537603333135900402052493424400177032082798179101694098677025203636384316182081864920080862225509707655257212112537343840213540224171334017716543830747800982256905325154467001614197802681214181990544948695921966299890701499014176712704
hqc-1-second = trans HQC-1.second refl

-- HQC-3: n = 35851, |x| = 101, |r| = 114. E|x·r| = 8531.8660, Var|x·r| = 3281.9547.
module HQC-3 = Instance 35849 100 35749 114 (from-yes (prime? 35851)) refl

hqc-3-first : HQC-3.S₁ ≡ 4262954940167822553307048680281631992571141339412118074981153913453829274079700047589656983396897725066083136500758674588383244453197143827416370429690908059696217606406023747826087561150684802940308600278052732951146297843109328130971880724391570436805866179013301215148009182301289492277726527834622652937441489002840771511004290989891686747515956614544211449571945233345868759368495284504165412929500901414515025760681002921042768664013282446418997816801287624068142747716722511287312151873864603211212522551752995090735598258257141780448600373176927729050604411286545982104753225690686318297336046671898267573381852257349254493184000
hqc-3-first = trans HQC-3.first refl

hqc-3-second : 2 * HQC-3.S₂ ≡ 72745200509524741343746277266527835805717318510552042488889888447188855069253394066754689535155173542266631695671342815958380519746327663904470810728820050540330099516769135551778064509513012937186794790706571248614762459823972728461472399532963443938217625256843254503164036859693008013519489007288376823321741974210241326402242873841427840872188719257653779141583893582306126708034632525042670544359501740896178725110275995420620947943907074345714086020125497608848480827627536849266220573493025676508015522530971235045205655243424324835948121435287381846932116712636193225784303675607592425306757684415691959017313144422650363697070899200
hqc-3-second = trans HQC-3.second refl

-- HQC-5: n = 57637, |x| = 132, |r| = 150. E|x·r| = 14370.0677, Var|x·r| = 5736.5805.
module HQC-5 = Instance 57635 131 57504 150 (from-yes (prime? 57637)) refl

hqc-5-first : HQC-5.S₁ ≡ 52521739157337420670499465091111874744305383785980495010676897611635130694409965197237404085786532297763200493672110938563445103887837580139108396971612848832907773996614637750781346934626804242595075680306525766315210487591841246893654324902780278720315422386806025858870062227249893768592676018115320893747348072755751149204011322614333471206656413511273212117329921289996967770109998419278820145979710728727106048115781625940346331956758270248769425278304747615868599360050002351567764716915804502953709615495150599615927367802832102775256590469098646315158563079343292120181424923869515580317306382136148493954378896318848048970210751436624480414625211643726094713692071642588563547890939938954430455574367400204513127073109276488316513800486862033159861045360869038158568698675983751659086085189898139860627175350301475372096324428107187333521543801110400
hqc-5-first = trans HQC-5.first refl

hqc-5-second : 2 * HQC-5.S₂ ≡ 1509523829744551267225562064870032488188441479094810628542115974947685459898580534057462488306926533476575780664729169378077700790185497087404050781899004017189455015177881336609264265270223962555537729218906339176697419263829777670167210762983524628523852818686405934041551758355974609890445024433716602792192016743703025385687626895253248698198391503670579851807877703876350131044211059637814354548571004479192054264637205500550124795332876353260569436384323671090134322955926515083212409311389355337343451946894730762174049828224617896499055993357967626831537651972532306753880005362388252935578496111189734957274956753150767564118937235471369419427185437923244162227871938584642052073024232832910870718947908611549285728863437849659649424684404604768156351491597278131393211162100342982171073639119296523170855931213631352901193775795679146001633771251096230400
hqc-5-second = trans HQC-5.second refl
