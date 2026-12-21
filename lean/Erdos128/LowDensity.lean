import Erdos128.Basic

open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace Erdos128

/-! Low density by neighborhood deletion with an exact rational potential.
Throughout the recursion n is the *original* order. Neither partial deletions
nor the final rounding incur an additive error. -/

namespace Low

/-- The two deletion inequalities, expressed without division. -/
def Admissible (H : ℚ → ℚ) : Prop :=
  ∀ s : ℚ, 1/2 ≤ s → s ≤ 1 →
    ∃ M : ℚ, 0 ≤ M ∧ M ≤ s/2 ∧ H (2*s-1) = s*M ∧
      H (2*s-1) - H 0 ≤ (2*s-1)*M ∧
      ∀ d : ℚ, H (2*s-1) - H (2*s-1-2*d) ≤ 2*(d^2 + M*(M-d))

def quartic (c A B t : ℚ) := c*(1+2*t+2*t^2) - A*t^3 + B*t^4
def deriv (c A B t : ℚ) := c*(2+4*t) - 3*A*t^2 + 4*B*t^3

/-- Discriminant after replacing the shifted quartic by a supporting line at
b. Multiplication by (1+t)^2 clears the denominator of M. -/
def certificate (c A B t b : ℚ) : ℚ :=
  16*(quartic c A B t)^2 - (2*quartic c A B t + (1+t)*deriv c A B b)^2 +
    2*(1+t)^2*(quartic c A B b - quartic c A B t + (t-b)*deriv c A B b)

private lemma tangent {c A B : ℚ} (hB : 0 < B) (hcv : 3*A^2 ≤ 16*B*c) (b y : ℚ) :
    quartic c A B b + (y-b)*deriv c A B b ≤ quartic c A B y := by
  have h0 : 0 ≤ 2*c - A*(y+2*b) + B*(y^2+2*y*b+3*b^2) := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 8*B by positivity)
    linarith only [hcv, sq_nonneg (2*B*(y+b)-A), sq_nonneg (4*B*b-A)]
  unfold quartic deriv
  linarith only [mul_nonneg (sq_nonneg (y-b)) h0]

private lemma full_step {c A B t b M : ℚ} (hB : 0 < B) (hcv : 3*A^2 ≤ 16*B*c)
    (hu : 0 < 1+t) (hM : 2*quartic c A B t = (1+t)*M)
    (hk : 0 ≤ certificate c A B t b) (d : ℚ) :
    quartic c A B t - quartic c A B (t-2*d) ≤ 2*(d^2 + M*(M-d)) := by
  have h1 : 0 ≤ 4*M^2 - (M+deriv c A B b)^2 +
      2*(quartic c A B b - quartic c A B t + (t-b)*deriv c A B b) := by
    apply nonneg_of_mul_nonneg_right _ (pow_pos hu 2)
    unfold certificate at hk
    rw [show 16 * (quartic c A B t)^2 = 4 * (2 * quartic c A B t)^2 by ring, hM] at hk
    linarith only [hk]
  linarith only [h1, tangent hB hcv b (t-2*d), sq_nonneg (2*d - M - deriv c A B b)]

theorem quartic_admissible (c A B : ℚ) (hB : 0 < B) (hBA : B ≤ A)
    (hAc : A ≤ c) (hc : 16*c ≤ 1) (hcv : 3*A^2 ≤ 16*B*c)
    (hk : ∀ t : ℚ, 0 ≤ t → t ≤ 1 → ∃ b, 0 ≤ certificate c A B t b) :
    Admissible (quartic c A B) := by
  intro s h0 h1
  let t := 2*s-1
  have ht : 0 ≤ t := by unfold t; linarith
  have ht' : t ≤ 1 := by unfold t; linarith
  have ht0 : 1+t = 2*s := by unfold t; ring
  have hu : 0 < 1+t := by linarith
  have hA : 0 ≤ A := by linarith
  have hc0 : 0 ≤ c := by linarith
  let M := 2*quartic c A B t / (1+t)
  have hm : 2*quartic c A B t = (1+t)*M := (mul_div_cancel₀ _ hu.ne').symm
  have hm' : quartic c A B t = s*M := by rw [ht0] at hm; linarith
  have hab : 0 ≤ A - B*t := sub_nonneg.mpr (by nlinarith)
  refine ⟨M, ?_, ?_, hm', ?_, ?_⟩
  · apply div_nonneg _ hu.le
    unfold quartic
    linarith only [hc0, mul_nonneg hc0 ht, mul_nonneg (show 0 ≤ 2*c-A*t by nlinarith)
      (sq_nonneg t), mul_nonneg hB.le (show 0 ≤ t^4 by positivity)]
  · apply (mul_le_mul_iff_right₀ hu).mp
    rw [← hm, show s = (1+t)/2 by linarith]
    unfold quartic
    linarith only [mul_nonneg hab (show 0 ≤ t^3 by positivity),
      mul_le_mul_of_nonneg_right hc (sq_nonneg (1+t)), hc0, mul_nonneg hc0 ht]
  · change quartic c A B t - quartic c A B 0 ≤ t*M
    apply (mul_le_mul_iff_right₀ hu).mp
    rw [mul_left_comm _ t M, ← hm]
    unfold quartic
    linarith only [mul_nonneg (show 0 ≤ t^3 by positivity)
      (add_nonneg (show 0 ≤ 2*c by positivity) (mul_nonneg hab (sub_nonneg.mpr ht')))]
  · obtain ⟨b, hb⟩ := hk t ht ht'
    exact full_step hB hcv hu hm hb
/-! ### Exact Bernstein certificates

On each interval [l,r], the following sums are in the basis
(t-l)^i (r-t)^(8-i), with the binomial factors absorbed in the numerators.
Each identity is checked by ring normalization over the rationals. -/

set_option maxHeartbeats 2400000 in
private theorem admissible_42 : Admissible (quartic (1/21) (1/40) (313/21000)) := by
  apply quartic_admissible <;> try norm_num
  intro t ht ht'
  refine ⟨t-2*(7/100+t/8), ?_⟩
  unfold certificate quartic deriv
  rcases le_total t (1/2) with hu0|hl1
  · have hx : 0 ≤ t := by linarith
    have hy : 0 ≤ (1/2-t) := by linarith
    calc
      0 ≤ (41898943821649309696*(1/2-t)^8 +
          299192434361660452864*t*(1/2-t)^7 +
          899156488352309891584*t^2*(1/2-t)^6 +
          1467971728384313748736*t^3*(1/2-t)^5 +
          1410507613300233891440*t^4*(1/2-t)^4 +
          810415737816146902816*t^5*(1/2-t)^3 +
          271386611716818437064*t^6*(1/2-t)^2 +
          49315511120696769784*t^7*(1/2-t) +
          3960464192734078791*t^8) /
          27562500000000000000 := by positivity
      _ = _ := by ring
  · have hx : 0 ≤ (t-1/2) := by linarith
    have hy : 0 ≤ (1-t) := by linarith
    calc
      0 ≤ (3960464192734078791*(1-t)^8 +
          14051915963048490872*(t-1/2)*(1-t)^7 +
          24541445613280484680*(t-1/2)^2*(1-t)^6 +
          78008626992012978464*(t-1/2)^3*(1-t)^5 +
          216923720214943793520*(t-1/2)^4*(1-t)^4 +
          301783145851909314816*(t-1/2)^5*(1-t)^3 +
          200164984267953362432*(t-1/2)^6*(1-t)^2 +
          53153179668230164480*(t-1/2)^7*(1-t) +
          1420963887216963584*(t-1/2)^8) /
          27562500000000000000 := by positivity
      _ = _ := by ring

set_option maxHeartbeats 2400000 in
private theorem admissible_43 : Admissible (quartic (2/43) (7/250) (707/43000)) := by
  apply quartic_admissible <;> try norm_num
  intro t ht ht'
  refine ⟨t-2*(7/100+t/8), ?_⟩
  unfold certificate quartic deriv
  rcases le_total t (1/2) with hu0|hl1
  · have hx : 0 ≤ t := by linarith
    have hy : 0 ≤ (1/2-t) := by linarith
    calc
      0 ≤ (165754024110166818816*(1/2-t)^8 +
          1169825867081492946944*t*(1/2-t)^7 +
          3464494964208039384064*t^2*(1/2-t)^6 +
          5554504547425946566656*t^3*(1/2-t)^5 +
          5229106934296728498240*t^4*(1/2-t)^4 +
          2954378086343040218336*t^5*(1/2-t)^3 +
          996075583236822717644*t^6*(1/2-t)^2 +
          196289437758990228764*t^7*(1/2-t) +
          19641483327780901311*t^8) /
          115562500000000000000 := by positivity
      _ = _ := by ring
  · have hx : 0 ≤ (t-1/2) := by linarith
    have hy : 0 ≤ (1-t) := by linarith
    calc
      0 ≤ (19641483327780901311*(1-t)^8 +
          117974295485504192212*(t-1/2)*(1-t)^7 +
          447869587322420461780*(t-1/2)^2*(1-t)^6 +
          1309600671589496964544*(t-1/2)^3*(1-t)^5 +
          2487279819673034787920*(t-1/2)^4*(1-t)^4 +
          2750773769466754550336*(t-1/2)^5*(1-t)^3 +
          1634963121510020129472*(t-1/2)^6*(1-t)^2 +
          436997203781382510080*(t-1/2)^7*(1-t) +
          25666979059950296064*(t-1/2)^8) /
          115562500000000000000 := by positivity
      _ = _ := by ring

set_option maxHeartbeats 2400000 in
private theorem admissible_23_1000 : Admissible (quartic (23/500) (29/1000) (17/1000)) := by
  apply quartic_admissible <;> try norm_num
  intro t ht ht'
  refine ⟨t-2*(7/100+t/8), ?_⟩
  unfold certificate quartic deriv
  rcases le_total t (1/2) with hu0|hl1
  · have hx : 0 ≤ t := by linarith
    have hy : 0 ≤ (1/2-t) := by linarith
    calc
      0 ≤ (87157592563019776*(1/2-t)^8 +
          611880947366211584*t*(1/2-t)^7 +
          1799507126861115904*t^2*(1/2-t)^6 +
          2858152228422518016*t^3*(1/2-t)^5 +
          2657929286027222640*t^4*(1/2-t)^4 +
          1479974180213230496*t^5*(1/2-t)^3 +
          493055160188811784*t^6*(1/2-t)^2 +
          97786744732230104*t^7*(1/2-t) +
          10188327428004471*t^8) /
          62500000000000000 := by positivity
      _ = _ := by ring
  · have hx : 0 ≤ (t-1/2) := by linarith
    have hy : 0 ≤ (1-t) := by linarith
    calc
      0 ≤ (10188327428004471*(1-t)^8 +
          65226494115841432*(t-1/2)*(1-t)^7 +
          265133405874091080*(t-1/2)^2*(1-t)^6 +
          786971872291185184*(t-1/2)^3*(1-t)^5 +
          1472135289564203120*(t-1/2)^4*(1-t)^4 +
          1592046182411082496*(t-1/2)^5*(1-t)^3 +
          920990940161121792*(t-1/2)^6*(1-t)^2 +
          235099957310074880*(t-1/2)^7*(1-t) +
          10939935434747904*(t-1/2)^8) /
          62500000000000000 := by positivity
      _ = _ := by ring

set_option maxHeartbeats 2400000 in
private theorem admissible_44 : Admissible (quartic (1/22) (29/1000) (23/1375)) := by
  apply quartic_admissible <;> try norm_num
  intro t ht ht'
  refine ⟨t-2*(7/100+t/8), ?_⟩
  unfold certificate quartic deriv
  rcases le_total t (1/2) with hu0|hl1
  · have hx : 0 ≤ t := by linarith
    have hy : 0 ≤ (1/2-t) := by linarith
    calc
      0 ≤ (2553041756666469376*(1/2-t)^8 +
          17842296781297577984*t*(1/2-t)^7 +
          52105441476968274304*t^2*(1/2-t)^6 +
          81809465960041031616*t^3*(1/2-t)^5 +
          74578563095304454140*t^4*(1/2-t)^4 +
          40064442259467729596*t^5*(1/2-t)^3 +
          12517796496472145059*t^6*(1/2-t)^2 +
          2255487701690239754*t^7*(1/2-t) +
          218120716928986071*t^8) /
          1890625000000000000 := by positivity
      _ = _ := by ring
  · have hx : 0 ≤ (t-1/2) := by linarith
    have hy : 0 ≤ (1-t) := by linarith
    calc
      0 ≤ (218120716928986071*(1-t)^8 +
          1234443769173537382*(t-1/2)*(1-t)^7 +
          5370488968855228455*(t-1/2)^2*(1-t)^6 +
          18406229940403631584*(t-1/2)^3*(1-t)^5 +
          37760576776153130120*(t-1/2)^4*(1-t)^4 +
          42887999649437404096*(t-1/2)^5*(1-t)^3 +
          25434527600827354992*(t-1/2)^6*(1-t)^2 +
          6538566999113482880*(t-1/2)^7*(1-t) +
          284797135207106304*(t-1/2)^8) /
          1890625000000000000 := by positivity
      _ = _ := by ring

set_option maxHeartbeats 2400000 in
private theorem admissible_45 : Admissible (quartic (2/45) (31/1000) (4/225)) := by
  apply quartic_admissible <;> try norm_num
  intro t ht ht'
  refine ⟨t-2*(7/100+t/8), ?_⟩
  unfold certificate quartic deriv
  rcases le_total t (1/2) with hu0|hl1
  · have hx : 0 ≤ t := by linarith
    have hy : 0 ≤ (1/2-t) := by linarith
    calc
      0 ≤ (64504695891672064*(1/2-t)^8 +
          445648180540542976*t*(1/2-t)^7 +
          1281298463828995456*t^2*(1/2-t)^6 +
          1968442586788479424*t^3*(1/2-t)^5 +
          1741437832900162460*t^4*(1/2-t)^4 +
          900284845632083644*t^5*(1/2-t)^3 +
          272028869029332651*t^6*(1/2-t)^2 +
          50589353581715506*t^7*(1/2-t) +
          5733542392658919*t^8) /
          50625000000000000 := by positivity
      _ = _ := by ring
  · have hx : 0 ≤ (t-1/2) := by linarith
    have hy : 0 ≤ (1-t) := by linarith
    calc
      0 ≤ (5733542392658919*(1-t)^8 +
          41147324700827198*(t-1/2)*(1-t)^7 +
          205934666863114495*(t-1/2)^2*(1-t)^6 +
          683182873767001376*(t-1/2)^3*(1-t)^5 +
          1316869995236932680*(t-1/2)^4*(1-t)^4 +
          1420755257706798144*(t-1/2)^5*(1-t)^3 +
          807754209907125488*(t-1/2)^6*(1-t)^2 +
          198117494658248320*(t-1/2)^7*(1-t) +
          6948973933043456*(t-1/2)^8) /
          50625000000000000 := by positivity
      _ = _ := by ring

set_option maxHeartbeats 2400000 in
private theorem admissible_50 : Admissible (quartic (1/25) (9/250) (1/50)) := by
  apply quartic_admissible <;> try norm_num
  intro t ht ht'
  refine ⟨t-2*(7+10*t)/100, ?_⟩
  unfold certificate quartic deriv
  rcases le_total t (1/4) with hu0|hl1
  · have hx : 0 ≤ t := by linarith
    have hy : 0 ≤ (1/4-t) := by linarith
    calc
      0 ≤ (37265016728576*(1/4-t)^8 +
          270658838857216*t*(1/4-t)^7 +
          846580281894080*t^2*(1/4-t)^6 +
          1485762528622720*t^3*(1/4-t)^5 +
          1596405831160640*t^4*(1/4-t)^4 +
          1072781581504656*t^5*(1/4-t)^3 +
          439278717467536*t^6*(1/4-t)^2 +
          100011286467640*t^7*(1/4-t) +
          9684364623275*t^8) /
          152587890625 := by positivity
      _ = _ := by ring
  rcases le_total t (3/8) with hu1|hl2
  · have hx : 0 ≤ (t-1/4) := by linarith
    have hy : 0 ≤ (3/8-t) := by linarith
    calc
      0 ≤ (2479197343558400*(3/8-t)^8 +
          16948923454842880*(t-1/4)*(3/8-t)^7 +
          49888101549593344*(t-1/4)^2*(3/8-t)^6 +
          82395568029402624*(t-1/4)^3*(3/8-t)^5 +
          83311850700121760*(t-1/4)^4*(3/8-t)^4 +
          52672873600977280*(t-1/4)^5*(3/8-t)^3 +
          20291611878742640*(t-1/4)^6*(3/8-t)^2 +
          4353885015554464*(t-1/4)^7*(3/8-t) +
          400488605182979*(t-1/4)^8) /
          152587890625 := by positivity
      _ = _ := by ring
  rcases le_total t (1/2) with hu2|hl3
  · have hx : 0 ≤ (t-3/8) := by linarith
    have hy : 0 ≤ (1/2-t) := by linarith
    calc
      0 ≤ (400488605182979*(1/2-t)^8 +
          2053932667373200*(t-3/8)*(1/2-t)^7 +
          4191945441473792*(t-3/8)^2*(1/2-t)^6 +
          4519022759334016*(t-3/8)^3*(1/2-t)^5 +
          3539260864593920*(t-3/8)^4*(1/2-t)^4 +
          3342165908701184*(t-3/8)^5*(1/2-t)^3 +
          3020923031449600*(t-3/8)^6*(1/2-t)^2 +
          1555326173970432*(t-3/8)^7*(1/2-t) +
          317829543100416*(t-3/8)^8) /
          152587890625 := by positivity
      _ = _ := by ring
  · have hx : 0 ≤ (t-1/2) := by linarith
    have hy : 0 ≤ (1-t) := by linarith
    calc
      0 ≤ (4849693956*(1-t)^8 +
          99058182192*(t-1/2)*(1-t)^7 +
          809780644495*(t-1/2)^2*(1-t)^6 +
          2971897480834*(t-1/2)^3*(1-t)^5 +
          5660369602545*(t-1/2)^4*(1-t)^4 +
          5873609315306*(t-1/2)^5*(1-t)^3 +
          3175698941827*(t-1/2)^6*(1-t)^2 +
          715427124520*(t-1/2)^7*(1-t) +
          9269641904*(t-1/2)^8) /
          152587890625 := by positivity
      _ = _ := by ring

/-! ### The averaging step

Using the positive part of M² - ε/2 lets us sum over all of W. A positive
degree vertex supplies the strict inequality. -/

variable {V : Type}

private lemma average (W : Finset V) (d Q : V → ℚ) (u s h M : ℚ)
    (hu : 0 < u) (hs : (#W : ℚ)*u = s)
    (hM : 0 ≤ M) (hM' : M ≤ s/2) (hh : 0 < h) (he : h ≤ s*M)
    (hd : ∀ v ∈ W, 0 ≤ d v) (hz : ∀ v ∈ W, d v = 0 → Q v = 0)
    (hd1 : (∑ v ∈ W, d v)*u = h) (hd2 : ∑ v ∈ W, Q v = ∑ v ∈ W, (d v)^2) :
    ∃ v ∈ W, 0 < d v ∧ (d v)^2 + M*(M-d v) - (s*M-h)/2 ≤ Q v := by
  let P := max 0 (M^2 - (s*M-h)/2)
  have hp : s*P ≤ M*h := by
    unfold P
    rcases le_total (M^2 - (s*M-h)/2) 0 with hp|hp
    · rw [max_eq_left hp, mul_zero]
      exact mul_nonneg hM hh.le
    rw [max_eq_right hp]
    linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hM')]
  have hn : ∃ v ∈ W, 0 < d v := by
    by_contra! hn
    have h0 := mul_nonpos_of_nonpos_of_nonneg (sum_nonpos hn) hu.le
    linarith
  by_contra! hbad
  have hlt (v : V) (hv : v ∈ W) (hpos : 0 < d v) :
      Q v < (d v)^2 + P - M*d v := by
    have hp' : M^2 - (s*M-h)/2 ≤ P := le_max_right _ _
    linarith only [hp', hbad v hv hpos]
  have hsum : ∑ v ∈ W, Q v < ∑ v ∈ W, ((d v)^2 + P - M*d v) := by
    obtain ⟨v,hv,hpos⟩ := hn
    refine sum_lt_sum (fun w hw => ?_) ⟨v,hv,hlt v hv hpos⟩
    rcases (hd w hw).eq_or_lt with h0|h0
    · rw [hz w hw h0.symm, ← h0]
      simpa using (show 0 ≤ P from le_max_left _ _)
    exact (hlt w hw h0).le
  rw [hd2, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hsum
  rw [← hs, ← hd1] at hp
  linarith only [hp, mul_lt_mul_of_pos_right hsum hu]

private lemma partial_step (H : ℚ → ℚ) (s M h d q : ℚ) (h0 : 1/2 ≤ s)
    (hm : H (2*s-1) = s*M) (he : h ≤ H (2*s-1))
    (hp : H (2*s-1) - H 0 ≤ (2*s-1)*M)
    (hd : 0 < d) (hd' : s-1/2 ≤ d) (hq : d^2 + M*(M-d) - (s*M-h)/2 ≤ q) :
    ∃ r : ℚ, 0 ≤ r ∧ r ≤ 1 ∧ s - r*d = 1/2 ∧ h - 2*r*q ≤ H 0 := by
  let r := (s-1/2)/d
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr h0) hd.le
  have hr' : r ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have heq : r*d = s-1/2 := div_mul_cancel₀ _ hd.ne'
  refine ⟨r,hr,hr',by linarith,?_⟩
  have h1 : M*d - (s*M-h)/2 ≤ q := by linarith only [hq, sq_nonneg (M-d)]
  have h2 : 0 ≤ s*M-h := by linarith
  linarith only [mul_le_mul_of_nonneg_left h1 hr, mul_le_mul_of_nonneg_right hr' h2,
    congrArg (M * ·) heq, hp, hm]

variable [Fintype V] (G : SimpleGraph V)

private def D (u : ℚ) (W : Finset V) (v : V) := deg G W v * u
private def Q (u : ℚ) (W : Finset V) (v : V) :=
  (∑ w ∈ near G W v, deg G W w) * u^2
private def density (u : ℚ) (W : Finset V) := 2 * edges G W * u^2

omit [Fintype V] in
private lemma find_vertex (u : ℚ) (W : Finset V) (s h M : ℚ)
    (hu : 0 < u) (hs : (#W : ℚ)*u = s) (hh : density G u W = h)
    (hM : 0 ≤ M) (hM' : M ≤ s/2) (h0 : 0 < h) (he : h ≤ s*M) :
    ∃ v ∈ W, 0 < D G u W v ∧
      (D G u W v)^2 + M*(M-D G u W v) - (s*M-h)/2 ≤ Q G u W v := by
  apply average W (D G u W) (Q G u W) u s h M hu hs hM hM' h0 he
  · intro v _
    rw [D, deg_card]
    positivity
  · intro v _ hz
    rw [D, deg_card, mul_eq_zero] at hz
    have hz' := card_eq_zero.mp (Nat.cast_eq_zero.mp (hz.resolve_right hu.ne'))
    simp [Q, hz']
  · rw [← hh]
    simp only [D, ← sum_mul, density, edges]
    ring
  · unfold Q D
    rw [← sum_mul, sum_near, sum_mul]
    exact sum_congr rfl fun v _ => by ring

/-- Removing fraction r of an independent neighborhood changes the cost
linearly, even if the neighborhood contains every vertex of positive degree. -/
private def removePart (W E : Finset V) (r : ℚ) (v : V) :=
  mark W v + (-r) * mark E v

private lemma removal (W E : Finset V) (r : ℚ) (hi : G.IsIndepSet ↑E) :
    cost G (removePart W E r) = edges G W - r * ∑ w ∈ E, deg G W w := by
  unfold removePart
  rw [cost_add, cost_mark, pair_scale, pair_mark, cost_scale, cost_mark, indep_edges G hi]
  ring

omit [Fintype V] in
private lemma removal_box (W E : Finset V) (h : E ⊆ W) (r : ℚ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (v : V) : 0 ≤ removePart W E r v ∧ removePart W E r v ≤ 1 := by
  by_cases hv : v ∈ E
  · simp [removePart, mark, hv, h hv]
    constructor <;> linarith
  simpa [removePart, mark, hv] using mark_box W v

private lemma removal_mass (W E : Finset V) (r : ℚ) :
    ∑ v, removePart W E r v = (#W : ℚ) - r * #E := by
  unfold removePart
  rw [sum_add_distrib, ← mul_sum, mass_mark, mass_mark]
  ring

private lemma full_removal (W E : Finset V) (h : E ⊆ W) (hi : G.IsIndepSet ↑E) :
    edges G (W \ E) = edges G W - ∑ w ∈ E, deg G W w := by
  have he : mark (W \ E) = removePart W E 1 := by
    funext v
    by_cases hv : v ∈ E
    · simp [mark, removePart, hv, h hv]
    simp [mark, removePart, hv]
  rw [← cost_mark, he, removal G _ _ _ hi, one_mul]

/-! ### Recursive construction -/

private theorem recurse (ht : G.CliqueFree 3) (H : ℚ → ℚ) (hH : Admissible H)
    (hzero : 0 ≤ H 0) (u : ℚ) (hu : 0 < u)
    (W : Finset V) (h0 : 1/2 ≤ (#W : ℚ)*u) (h1 : (#W : ℚ)*u ≤ 1)
    (he : density G u W ≤ H (2*((#W : ℚ)*u)-1)) :
    ∃ x : V → ℚ, (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧ (∀ v ∉ W, x v = 0) ∧
      1 ≤ 2*(∑ v, x v)*u ∧ 2 * cost G x * u^2 ≤ H 0 := by
  let s := (#W : ℚ)*u
  let h := density G u W
  by_cases hbase : h ≤ H 0
  · refine ⟨mark W, mark_box W, fun v hv => by simp [mark, hv], ?_, ?_⟩
    · rw [mass_mark]
      linarith
    rw [cost_mark]
    exact hbase
  obtain ⟨M, hm, hm', hM, hp, hf⟩ := hH s h0 h1
  have hh : 0 < h := hzero.trans_lt (lt_of_not_ge hbase)
  have hm0 : h ≤ s*M := he.trans_eq hM
  obtain ⟨v, _, hd, hq⟩ := find_vertex G u W s h M hu rfl rfl hm hm' hh hm0
  let E := near G W v
  let d := D G u W v
  have hdu : d = (#E : ℚ)*u := by unfold d D E; rw [deg_card]
  have hE : E ⊆ W := filter_subset _ _
  have hi : G.IsIndepSet ↑E := near_indep G ht W v
  rcases le_total d (s-1/2) with hsmall|hlarge
  · have hd' : 0 < #E := by
      by_contra! hz
      have hdz : d = 0 := by rw [hdu, Nat.eq_zero_of_le_zero hz]; simp
      exact hd.ne' hdz
    have hlt : #(W \ E) < #W := by
      rw [card_sdiff_of_subset hE]
      have := card_le_card hE
      omega
    have hs : (#(W \ E) : ℚ)*u = s-d := by
      rw [card_sdiff_of_subset hE, Nat.cast_sub (card_le_card hE), sub_mul, hdu]
    have hh' : density G u (W \ E) = h - 2*Q G u W v := by
      unfold h density Q
      rw [full_removal G W E hE hi]
      unfold E
      ring
    have he' : density G u (W \ E) ≤ H (2*((#(W \ E) : ℚ)*u)-1) := by
      rw [hs, hh', show 2*(s-d)-1 = 2*s-1-2*d by ring]
      linarith only [hf d, hM, hq]
    obtain ⟨x, hx, hxw, hmass, hc⟩ := recurse ht H hH hzero u hu (W \ E)
      (by rw [hs]; linarith) (by rw [hs]; change s ≤ 1 at h1; linarith) he'
    exact ⟨x, hx, fun w hw => hxw w (fun hw' => hw (mem_sdiff.mp hw').1), hmass, hc⟩
  · obtain ⟨r,hr,hr',hmass,hc⟩ :=
      partial_step H s M h d (Q G u W v) h0 hM he hp hd hlarge hq
    refine ⟨removePart W E r, removal_box W E hE r hr hr', ?_, ?_, ?_⟩
    · intro w hw
      have : w ∉ E := fun hw' => hw (hE hw')
      simp [removePart, mark, hw, this]
    · rw [removal_mass]
      rw [hdu] at hmass
      unfold s at hmass
      linarith
    · rw [removal G W E r hi]
      unfold h density Q at hc
      unfold E
      linarith only [hc]
termination_by #W

/-- A potential gives an exact all-orders theorem, including the n=0 case. -/
theorem of_admissible (ht : G.CliqueFree 3) (p q : ℕ) (H : ℚ → ℚ)
    (hH : Admissible H) (hzero : 0 ≤ H 0) (htarget : q * H 0 ≤ 2 * p)
    (he : 2 * (G.edgeSet.ncard : ℚ) ≤ H 1 * (Fintype.card V : ℚ)^2) :
    Good G p q := by
  by_cases hn : Fintype.card V = 0
  · apply good_of_fractional G p q (fun _ => 0) (by simp) (by simp [hn])
    simp [cost, pairCost, hn]
  let n := (Fintype.card V : ℚ)
  have hn' : 0 < n := by unfold n; exact_mod_cast Nat.pos_of_ne_zero hn
  have hs : (#(univ : Finset V) : ℚ)*n⁻¹ = 1 := by
    rw [card_univ]
    exact mul_inv_cancel₀ hn'.ne'
  have he' : density G n⁻¹ univ ≤ H (2*((#(univ : Finset V) : ℚ)*n⁻¹)-1) := by
    rw [hs, show (2 : ℚ)*1-1 = 1 by norm_num, density, edges_univ, inv_pow, ← div_eq_mul_inv]
    exact (div_le_iff₀ (pow_pos hn' 2)).mpr he
  obtain ⟨x,hx,_,hm,hc⟩ := recurse G ht H hH hzero n⁻¹ (inv_pos.mpr hn') univ
    (by rw [hs]; norm_num) hs.le he'
  apply good_of_fractional G p q x hx
  · rw [← div_eq_mul_inv, le_div_iff₀ hn', one_mul] at hm
    exact hm
  · rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hn' 2)] at hc
    change (q : ℚ)*cost G x ≤ (p : ℚ)*n^2
    linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℚ) q),
      mul_le_mul_of_nonneg_right htarget (sq_nonneg n)]

end Low

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Parameterized rational low-density bound. The edge threshold is d/2000,
and the desired sparse-half constant is p/q. -/
theorem low_density_param (ht : G.CliqueFree 3) (p q d : ℕ) (c A B : ℚ)
    (hadm : Low.Admissible (Low.quartic c A B)) (hc : 0 ≤ c) (htarget : q*c ≤ 2*p)
    (hend : d / (1000 : ℚ) ≤ 5*c - A + B)
    (he : 2000 * G.edgeSet.ncard ≤ d * Fintype.card V ^ 2) : Good G p q := by
  apply Low.of_admissible G ht p q _ hadm
  · simpa [Low.quartic] using hc
  · simpa [Low.quartic] using htarget
  · have h : 2000 * (G.edgeSet.ncard : ℚ) ≤ d * (Fintype.card V : ℚ)^2 := by exact_mod_cast he
    unfold Low.quartic
    linarith only [h, mul_le_mul_of_nonneg_right hend (sq_nonneg (Fintype.card V : ℚ))]

theorem low_density_42 (ht : G.CliqueFree 3)
    (he : 2000 * G.edgeSet.ncard ≤ 228 * Fintype.card V ^ 2) : Good G 1 42 :=
  low_density_param G ht 1 42 228 _ _ _ Low.admissible_42
    (by norm_num) (by norm_num) (by norm_num) he

theorem low_density_43 (ht : G.CliqueFree 3)
    (he : 2000 * G.edgeSet.ncard ≤ 221 * Fintype.card V ^ 2) : Good G 1 43 :=
  low_density_param G ht 1 43 221 _ _ _ Low.admissible_43
    (by norm_num) (by norm_num) (by norm_num) he

theorem low_density_23_1000 (ht : G.CliqueFree 3)
    (he : 2000 * G.edgeSet.ncard ≤ 218 * Fintype.card V ^ 2) : Good G 23 1000 :=
  low_density_param G ht 23 1000 218 _ _ _ Low.admissible_23_1000
    (by norm_num) (by norm_num) (by norm_num) he

theorem low_density_44 (ht : G.CliqueFree 3)
    (he : 2000 * G.edgeSet.ncard ≤ 215 * Fintype.card V ^ 2) : Good G 1 44 :=
  low_density_param G ht 1 44 215 _ _ _ Low.admissible_44
    (by norm_num) (by norm_num) (by norm_num) he

theorem low_density_45 (ht : G.CliqueFree 3)
    (he : 2000 * G.edgeSet.ncard ≤ 209 * Fintype.card V ^ 2) : Good G 1 45 :=
  low_density_param G ht 1 45 209 _ _ _ Low.admissible_45
    (by norm_num) (by norm_num) (by norm_num) he

theorem low_density_50 (ht : G.CliqueFree 3)
    (he : 2000 * G.edgeSet.ncard ≤ 184 * Fintype.card V ^ 2) : Good G 1 50 :=
  low_density_param G ht 1 50 184 _ _ _ Low.admissible_50
    (by norm_num) (by norm_num) (by norm_num) he

theorem low_density_23_250 (ht : G.CliqueFree 3)
    (he : 250 * G.edgeSet.ncard ≤ 23 * Fintype.card V ^ 2) : Good G 1 50 :=
  low_density_50 G ht (by omega)

theorem low_density_exact_50 (V : Type) [Fintype V] (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (he : 250 * G.edgeSet.ncard ≤ 23 * Fintype.card V ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  simpa only [one_mul] using (low_density_23_250 G ht he).witness

end Erdos128
