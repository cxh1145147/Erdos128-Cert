import Erdos128.Basic

open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace Erdos128

/-! Independent-set expansion. We count vertices in units of one, keeping n/2
as a rational in the bound but stopping at the integer floor in the construction. -/

variable {V : Type} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
private lemma deg_le (B : Finset V) (v : V) : deg G B v ≤ #B := by
  rw [deg_card]
  exact_mod_cast card_filter_le B (G.Adj v)

omit [Fintype V] in
private lemma edges_le (B : Finset V) : edges G B ≤ (#B : ℚ)^2 / 2 := by
  unfold edges
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa [sq] using sum_le_sum (s := B) (fun v _ => deg_le G B v)

private lemma edges_union (B E : Finset V) (h : Disjoint B E) :
    edges G (B ∪ E) = edges G B + (∑ w ∈ E, deg G B w) + edges G E := by
  have he : mark (B ∪ E) = fun v => mark B v + mark E v := by
    funext v
    by_cases hv : v ∈ B
    · simp [mark, hv, disjoint_left.mp h hv]
    simp [mark, hv]
  rw [← cost_mark, he, cost_add, cost_mark, pair_mark, cost_mark]

omit [Fintype V] in
private lemma small_cross (B E : Finset V) (c : ℚ) (h : ∀ w ∈ E, deg G B w ≤ c) :
    ∑ w ∈ E, deg G B w ≤ #E * c := by
  simpa using sum_le_sum h

/- Two vertices with more than half of B as neighbors must be nonadjacent. -/
omit [Fintype V] in
theorem heavy_independent (ht : G.CliqueFree 3) (B C : Finset V)
    (h : ∀ v ∈ C, (#B : ℚ)/2 < deg G B v) : G.IsIndepSet ↑C := by
  intro v hv w hw hne hadj
  have hd : Disjoint (near G B v) (near G B w) := by
    refine disjoint_left.mpr fun u hu hu' => ?_
    exact G.isIndepSet_neighborSet_of_triangleFree ht u
      (mem_filter.mp hu).2.symm (mem_filter.mp hu').2.symm hne hadj
  have hsub : near G B v ∪ near G B w ⊆ B := union_subset
    (filter_subset _ _) (filter_subset _ _)
  have hn := card_le_card hsub
  rw [card_union_of_disjoint hd] at hn
  have hh : deg G B v + deg G B w ≤ #B := by
    rw [deg_card, deg_card]
    exact_mod_cast hn
  linarith [h v hv, h w hw]

/-- Start at a maximum independent set and maximize the size under the linear
budget. Any single cheap insertion would contradict this maximality. -/
private lemma greedy (m : ℕ) (ha : G.indepNum ≤ m) (b : ℚ) :
    ∃ B : Finset V, G.indepNum ≤ #B ∧ #B ≤ m ∧
      edges G B ≤ b * (#B - (G.indepNum : ℚ)) ∧
      (#B < m → ∀ w ∉ B, b < deg G B w) := by
  let P (B : Finset V) := G.indepNum ≤ #B ∧ #B ≤ m ∧
    edges G B ≤ b * (#B - (G.indepNum : ℚ))
  obtain ⟨A,hA⟩ := G.exists_isNIndepSet_indepNum
  have h0 : P A := by
    unfold P
    rw [hA.card_eq, indep_edges G hA.isIndepSet]
    simp [ha]
  obtain ⟨B, hB, hmax⟩ := exists_max_image (univ.filter P) card
    ⟨A, mem_filter.mpr ⟨mem_univ _, h0⟩⟩
  obtain ⟨h1,h2,h3⟩ := (mem_filter.mp hB).2
  refine ⟨B,h1,h2,h3,fun hm w hw => ?_⟩
  by_contra! hd
  have hdis : Disjoint B {w} := by simpa
  have hc : #(B ∪ {w}) = #B + 1 := by rw [card_union_of_disjoint hdis, card_singleton]
  have hP : P (B ∪ {w}) := by
    refine ⟨by omega, by omega, ?_⟩
    rw [edges_union G _ _ hdis, hc, sum_singleton]
    have hzero : edges G {w} = 0 := by simp [edges, deg]
    rw [hzero, Nat.cast_add, Nat.cast_one]
    linarith
  have := hmax _ (mem_filter.mpr ⟨mem_univ _, hP⟩)
  omega

/- Double-count the degree deficits plus r. For d in [r,s/2],
(s/2-d+r)d ≥ r*s/2, so a single averaging step suffices. -/
omit [Fintype V] in
private lemma deficit (B D : Finset V) (r : ℚ) (hB : B.Nonempty)
    (hr : 0 ≤ r) (hd : 2*r ≤ #D)
    (h : ∀ w ∈ D, r ≤ deg G B w ∧ deg G B w ≤ (#B : ℚ)/2) :
    ∃ v ∈ B, r^2 ≤ ∑ w ∈ near G D v, ((#B : ℚ)/2 - deg G B w + r) := by
  let f (w : V) := (#B : ℚ)/2 - deg G B w + r
  by_contra! hn
  have hlt : ∑ v ∈ B, ∑ w ∈ near G D v, f w < ∑ _v ∈ B, r^2 :=
    sum_lt_sum_of_nonempty hB hn
  rw [sum_near] at hlt
  have hlo : ∑ _w ∈ D, r * ((#B : ℚ)/2) ≤ ∑ w ∈ D, f w * deg G B w := by
    refine sum_le_sum fun w hw => ?_
    unfold f
    linarith only [mul_nonneg (sub_nonneg.mpr (h w hw).1) (sub_nonneg.mpr (h w hw).2)]
  have hi := hlo.trans_lt hlt
  simp only [sum_const, nsmul_eq_mul] at hi
  linarith only [hi, mul_le_mul_of_nonneg_right hd
    (show 0 ≤ r * ((#B : ℚ)/2) by positivity)]

private lemma fill (ht : G.CliqueFree 3) (B D : Finset V) (r : ℕ)
    (hB : B.Nonempty) (hdis : Disjoint B D) (hd : 2*r ≤ #D)
    (h : ∀ w ∈ D, r ≤ deg G B w ∧ deg G B w ≤ (#B : ℚ)/2) :
    ∃ S : Finset V, #S = #B + r ∧ edges G S ≤ edges G B + (#B : ℚ)/2*r := by
  obtain ⟨v, _, hv⟩ := deficit G B D r hB (Nat.cast_nonneg _) (by exact_mod_cast hd) h
  let E := near G D v
  have hE : E ⊆ D := filter_subset _ _
  have hi : G.IsIndepSet ↑E := near_indep G ht D v
  by_cases hz : r ≤ #E
  · obtain ⟨S, hs, hsize⟩ := exists_subset_card_eq hz
    have hds := hdis.mono_right (hs.trans hE)
    have hsi : G.IsIndepSet ↑S := fun _ hu _ hw => hi (hs hu) (hs hw)
    refine ⟨B ∪ S, by rw [card_union_of_disjoint hds, hsize], ?_⟩
    rw [edges_union G B S hds, indep_edges G hsi, add_zero, mul_comm _ (r : ℚ), ← hsize]
    exact add_le_add le_rfl (small_cross G B S _ fun w hw => (h w (hE (hs hw))).2)
  have hle : r - #E ≤ #(D \ E) := by rw [card_sdiff_of_subset hE]; omega
  obtain ⟨F, hf, hsize⟩ := exists_subset_card_eq hle
  have hfd : F ⊆ D := fun u hu => (mem_sdiff.mp (hf hu)).1
  have hEF : Disjoint E F :=
    disjoint_left.mpr fun _ he hf' => (mem_sdiff.mp (hf hf')).2 he
  have hBE := hdis.mono_right hE
  have hBF := hdis.mono_right hfd
  have hBEF : Disjoint (B ∪ E) F := disjoint_union_left.mpr ⟨hBF,hEF⟩
  refine ⟨B ∪ E ∪ F, ?_, ?_⟩
  · rw [card_union_of_disjoint hBEF, card_union_of_disjoint hBE]
    omega
  rw [edges_union G _ _ hBEF, edges_union G _ _ hBE, indep_edges G hi]
  have hc : ∑ w ∈ F, deg G (B ∪ E) w ≤ #F * ((#B : ℚ)/2 + #E) := by
    apply small_cross
    intro w hw
    unfold deg
    rw [sum_union hBE]
    exact add_le_add (h w (hfd hw)).2 (deg_le G E w)
  have hsize' : (#F : ℚ) = r - (#E : ℚ) := by
    rw [hsize, Nat.cast_sub (by omega)]
  change (r : ℚ)^2 ≤ ∑ w ∈ E, ((#B : ℚ)/2 - deg G B w + r) at hv
  rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at hv
  have he := edges_le G F
  rw [hsize'] at hc he
  linarith only [hc, he, hv, sq_nonneg ((r : ℚ) - #E)]

/-- Expansion bound with an explicit witness for the intermediate size s. -/
theorem independent_expansion (ht : G.CliqueFree 3)
    (ha : G.indepNum ≤ Fintype.card V / 2) :
    ∃ (S : Set V) (s : ℚ), S.ncard = Fintype.card V / 2 ∧
      G.indepNum ≤ s ∧ s ≤ (Fintype.card V : ℚ)/2 ∧
      ((G.induce S).edgeSet.ncard : ℚ) ≤
        ((Fintype.card V : ℚ)/2 - G.indepNum)*(s - G.indepNum) +
          s/2*((Fintype.card V : ℚ)/2 - s) := by
  let m := Fintype.card V / 2
  let b := (Fintype.card V : ℚ)/2 - G.indepNum
  have hm : (m : ℚ) ≤ (Fintype.card V : ℚ)/2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 2)]
    exact_mod_cast (show m * 2 ≤ Fintype.card V by unfold m; omega)
  obtain ⟨B, hA, hB, hb, hstop⟩ := greedy G m ha b
  have hs : (#B : ℚ) ≤ (Fintype.card V : ℚ)/2 := le_trans (by exact_mod_cast hB) hm
  let r := m - #B
  have hr : (r : ℚ) ≤ (Fintype.card V : ℚ)/2 - #B := by
    rw [show r = m - #B by rfl, Nat.cast_sub hB]
    linarith
  suffices ∃ S : Finset V, #S = #B + r ∧ edges G S ≤ edges G B + (#B : ℚ)/2*r by
    obtain ⟨S,hc,he⟩ := this
    refine ⟨↑S,#B,?_,by exact_mod_cast hA,hs,?_⟩
    · rw [Set.ncard_coe_finset, hc, Nat.add_sub_of_le hB]
    rw [← edges_eq]
    exact he.trans (add_le_add hb (mul_le_mul_of_nonneg_left hr (by positivity)))
  by_cases he : #B = m
  · exact ⟨B, by simp [r, he], by simp [r, he]⟩
  have hlt : #B < m := lt_of_le_of_ne hB he
  have hne : B.Nonempty := by
    by_contra! hh
    have hn : 0 < Fintype.card V := by unfold m at hlt; omega
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hn
    have h0 := hstop hlt v (by simp [hh])
    have hba : b ≥ 0 := sub_nonneg.mpr (le_trans (by exact_mod_cast ha : (G.indepNum : ℚ) ≤ m) hm)
    simp [deg,hh] at h0
    linarith
  let C := (univ \ B).filter fun w => (#B : ℚ)/2 < deg G B w
  let D := (univ \ B) \ C
  have hci : G.IsIndepSet ↑C := heavy_independent G ht B C fun _ hw => (mem_filter.mp hw).2
  have hc := hci.card_le_indepNum
  apply fill G ht B D r hne
  · exact disjoint_left.mpr fun _ hw hw' => (mem_sdiff.mp (mem_sdiff.mp hw').1).2 hw
  · have hc' : C ⊆ univ \ B := filter_subset _ _
    unfold D r m
    rw [card_sdiff_of_subset hc', card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  · intro w hw
    obtain ⟨hw',hwc⟩ := mem_sdiff.mp hw
    have hh : (G.indepNum : ℚ) ≤ #B := by exact_mod_cast hA
    exact ⟨le_trans (by unfold b; linarith) (hstop hlt w (mem_sdiff.mp hw').2).le,
      le_of_not_gt fun hg => hwc (mem_filter.mpr ⟨hw',hg⟩)⟩


/-- Maximum of the expansion parabola when the available independent
set has proportion at least t (a valid upper bound also for t below 1/4). -/
def expansionBound (t : ℚ) := t/2*(1/2-t) + (max 0 (3/4-2*t))^2/2

theorem expansionBound_large {t : ℚ} (h : 3/8 ≤ t) :
    expansionBound t = t/2*(1/2-t) := by
  unfold expansionBound
  rw [max_eq_left (by linarith)]
  ring

theorem expansionBound_small {t : ℚ} (h : t ≤ 3/8) :
    expansionBound t = 9/32 - 5/4*t + 3/2*t^2 := by
  unfold expansionBound
  rw [max_eq_right (by linarith)]
  ring

private lemma optimize {n a s t : ℚ} (hn : 0 ≤ n) (ht : t*n ≤ a) (ha : a ≤ s)
    (hs : s ≤ n/2) :
    (n/2 - a)*(s-a) + s/2*(n/2-s) ≤ expansionBound t * n^2 := by
  let u := max 0 (3/4-2*t)
  have h1 : (n/2-a)*(s-a) ≤ (n/2-t*n)*(s-t*n) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h2 : (3/4-2*t)*n ≤ u*n := mul_le_mul_of_nonneg_right (le_max_right _ _) hn
  unfold expansionBound
  linarith only [h1, mul_le_mul_of_nonneg_right h2 (show 0 ≤ s-t*n by linarith),
    sq_nonneg (s - t*n - u*n)]

theorem good_of_indepNum (ht : G.CliqueFree 3) (p q : ℕ) (t : ℚ)
    (ha : t * Fintype.card V ≤ G.indepNum) (hc : q * expansionBound t ≤ p) :
    Good G p q := by
  rcases le_total (Fintype.card V / 2) G.indepNum with h|h
  · obtain ⟨A, hA⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨S, hs, he⟩ := exists_subset_card_eq (s := A) (n := Fintype.card V / 2)
      (by rw [hA.card_eq]; exact h)
    have hi : G.IsIndepSet ↑S := fun _ hv _ hw => hA.isIndepSet (hs hv) (hs hw)
    have hz := indep_edges G hi
    rw [edges_eq, Nat.cast_eq_zero] at hz
    exact ⟨↑S,(Set.ncard_coe_finset S).trans he, by
      exact (congrArg (q * ·) hz).le.trans (by simp)⟩
  obtain ⟨S, s, hs, h1, h2, he⟩ := independent_expansion G ht h
  refine ⟨S,hs,?_⟩
  have h3 := he.trans (optimize (Nat.cast_nonneg _) ha h1 h2)
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℚ) q)
  rw [← mul_assoc] at h4
  exact_mod_cast h4.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

theorem maxDegree_le_indepNum [DecidableRel G.Adj] (ht : G.CliqueFree 3) :
    G.maxDegree ≤ G.indepNum := by
  apply G.maxDegree_le_of_forall_degree_le
  intro v
  rw [← G.card_neighborFinset_eq_degree]
  apply IsIndepSet.card_le_indepNum
  simpa using G.isIndepSet_neighborSet_of_triangleFree ht v

theorem good_of_maxDegree [DecidableRel G.Adj] (ht : G.CliqueFree 3) (p q : ℕ) (t : ℚ)
    (hd : t * Fintype.card V ≤ G.maxDegree) (hc : q * expansionBound t ≤ p) :
    Good G p q :=
  good_of_indepNum G ht p q t (hd.trans (by exact_mod_cast maxDegree_le_indepNum G ht)) hc

theorem high_density (ht : G.CliqueFree 3) (p q : ℕ) (t : ℚ)
    (hc : q * expansionBound t ≤ p)
    (he : t * (Fintype.card V : ℚ)^2 ≤ 2 * G.edgeSet.ncard) : Good G p q := by
  apply good_of_maxDegree G ht p q t _ hc
  by_cases hn : Fintype.card V = 0
  · simp [hn]
  have h := sum_le_sum (s := univ) fun v _ => G.degree_le_maxDegree v
  rw [G.sum_degrees_eq_twice_card_edges, sum_const, card_univ, smul_eq_mul] at h
  have hh : #G.edgeFinset = G.edgeSet.ncard :=
    (Set.toFinset_card _).trans (Set.fintypeCard_eq_ncard _)
  rw [hh] at h
  have hn' : (0 : ℚ) < Fintype.card V := by exact_mod_cast Nat.pos_of_ne_zero hn
  apply (mul_le_mul_iff_right₀ hn').mp
  rw [show (Fintype.card V : ℚ)*(t * Fintype.card V) = t*(Fintype.card V : ℚ)^2 by ring]
  exact he.trans (by exact_mod_cast h)

/-- A counterexample forces both strict caps. The scaled inequalities have
no division by the order, which also handles the empty graph. -/
theorem indep_degree_reduction [DecidableRel G.Adj] (ht : G.CliqueFree 3)
    (p q : ℕ) (t : ℚ) (hc : q * expansionBound t ≤ p) (h : ¬Good G p q) :
    (G.indepNum : ℚ) < t * Fintype.card V ∧ (G.maxDegree : ℚ) < t * Fintype.card V :=
  ⟨lt_of_not_ge fun ha => h (good_of_indepNum G ht p q t ha hc),
   lt_of_not_ge fun hd => h (good_of_maxDegree G ht p q t hd hc)⟩

theorem high_density_param (ht : G.CliqueFree 3) (p q d : ℕ)
    (hc : q * expansionBound (d / 1000) ≤ p)
    (he : 2000 * G.edgeSet.ncard ≥ d * Fintype.card V ^ 2) : Good G p q := by
  apply high_density G ht p q _ hc
  have h : (d : ℚ) * (Fintype.card V : ℚ)^2 ≤ 2000 * G.edgeSet.ncard := by exact_mod_cast he
  linarith

theorem high_density_42 (ht : G.CliqueFree 3)
    (he : 2000 * G.edgeSet.ncard ≥ 373 * Fintype.card V ^ 2) : Good G 1 42 :=
  high_density_param G ht 1 42 373 (by norm_num [expansionBound, max_def]) he

theorem reduction_42 [DecidableRel G.Adj] (ht : G.CliqueFree 3) (h : ¬Good G 1 42) :
    1000 * G.indepNum < 373 * Fintype.card V ∧ 1000 * G.maxDegree < 373 * Fintype.card V := by
  obtain ⟨ha,hd⟩ := indep_degree_reduction G ht 1 42 (373/1000)
    (by norm_num [expansionBound, max_def]) h
  constructor
  · exact_mod_cast (show (1000 : ℚ)*G.indepNum < 373*Fintype.card V by linarith)
  · exact_mod_cast (show (1000 : ℚ)*G.maxDegree < 373*Fintype.card V by linarith)

theorem high_density_43 (ht : G.CliqueFree 3)
    (he : 2000 * G.edgeSet.ncard ≥ 377 * Fintype.card V ^ 2) : Good G 1 43 :=
  high_density_param G ht 1 43 377 (by norm_num [expansionBound, max_def]) he

theorem reduction_43 [DecidableRel G.Adj] (ht : G.CliqueFree 3) (h : ¬Good G 1 43) :
    1000 * G.indepNum < 377 * Fintype.card V ∧ 1000 * G.maxDegree < 377 * Fintype.card V := by
  obtain ⟨ha,hd⟩ := indep_degree_reduction G ht 1 43 (377/1000)
    (by norm_num [expansionBound, max_def]) h
  constructor
  · exact_mod_cast (show (1000 : ℚ)*G.indepNum < 377*Fintype.card V by linarith)
  · exact_mod_cast (show (1000 : ℚ)*G.maxDegree < 377*Fintype.card V by linarith)

theorem high_density_23_1000 (ht : G.CliqueFree 3)
    (he : 2000 * G.edgeSet.ncard ≥ 379 * Fintype.card V ^ 2) : Good G 23 1000 :=
  high_density_param G ht 23 1000 379 (by norm_num [expansionBound, max_def]) he

theorem reduction_23_1000 [DecidableRel G.Adj] (ht : G.CliqueFree 3) (h : ¬Good G 23 1000) :
    1000 * G.indepNum < 379 * Fintype.card V ∧ 1000 * G.maxDegree < 379 * Fintype.card V := by
  obtain ⟨ha,hd⟩ := indep_degree_reduction G ht 23 1000 (379/1000)
    (by norm_num [expansionBound, max_def]) h
  constructor
  · exact_mod_cast (show (1000 : ℚ)*G.indepNum < 379*Fintype.card V by linarith)
  · exact_mod_cast (show (1000 : ℚ)*G.maxDegree < 379*Fintype.card V by linarith)

theorem high_density_44 (ht : G.CliqueFree 3)
    (he : 2000 * G.edgeSet.ncard ≥ 381 * Fintype.card V ^ 2) : Good G 1 44 :=
  high_density_param G ht 1 44 381 (by norm_num [expansionBound, max_def]) he

theorem reduction_44 [DecidableRel G.Adj] (ht : G.CliqueFree 3) (h : ¬Good G 1 44) :
    1000 * G.indepNum < 381 * Fintype.card V ∧ 1000 * G.maxDegree < 381 * Fintype.card V := by
  obtain ⟨ha,hd⟩ := indep_degree_reduction G ht 1 44 (381/1000)
    (by norm_num [expansionBound, max_def]) h
  constructor
  · exact_mod_cast (show (1000 : ℚ)*G.indepNum < 381*Fintype.card V by linarith)
  · exact_mod_cast (show (1000 : ℚ)*G.maxDegree < 381*Fintype.card V by linarith)

theorem high_density_45 (ht : G.CliqueFree 3)
    (he : 2000 * G.edgeSet.ncard ≥ 385 * Fintype.card V ^ 2) : Good G 1 45 :=
  high_density_param G ht 1 45 385 (by norm_num [expansionBound, max_def]) he

theorem reduction_45 [DecidableRel G.Adj] (ht : G.CliqueFree 3) (h : ¬Good G 1 45) :
    1000 * G.indepNum < 385 * Fintype.card V ∧ 1000 * G.maxDegree < 385 * Fintype.card V := by
  obtain ⟨ha,hd⟩ := indep_degree_reduction G ht 1 45 (385/1000)
    (by norm_num [expansionBound, max_def]) h
  constructor
  · exact_mod_cast (show (1000 : ℚ)*G.indepNum < 385*Fintype.card V by linarith)
  · exact_mod_cast (show (1000 : ℚ)*G.maxDegree < 385*Fintype.card V by linarith)

theorem high_density_50 (ht : G.CliqueFree 3)
    (he : 2000 * G.edgeSet.ncard ≥ 400 * Fintype.card V ^ 2) : Good G 1 50 :=
  high_density_param G ht 1 50 400 (by norm_num [expansionBound, max_def]) he

theorem reduction_50 [DecidableRel G.Adj] (ht : G.CliqueFree 3) (h : ¬Good G 1 50) :
    1000 * G.indepNum < 400 * Fintype.card V ∧ 1000 * G.maxDegree < 400 * Fintype.card V := by
  obtain ⟨ha,hd⟩ := indep_degree_reduction G ht 1 50 (400/1000)
    (by norm_num [expansionBound, max_def]) h
  constructor
  · exact_mod_cast (show (1000 : ℚ)*G.indepNum < 400*Fintype.card V by linarith)
  · exact_mod_cast (show (1000 : ℚ)*G.maxDegree < 400*Fintype.card V by linarith)

end Erdos128
