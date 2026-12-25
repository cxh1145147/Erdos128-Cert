import Erdos128.Spec
import Erdos128.GraphSums

open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace Erdos128

/-! Exact rational costs, deterministic rounding and uniform blow-ups. -/

theorem rational_iff (num den : ℕ) :
    Erdos128RationalBound num den ↔ SparseHalfBound num den := by
  constructor
  · intro h V _ G ht
    by_contra hn
    apply h V G _ ht
    intro S hs
    exact lt_of_not_ge fun he => hn ⟨S, hs, he⟩
  · intro h V _ G hd ht
    obtain ⟨S, hs, he⟩ := h V G ht
    exact (not_lt_of_ge he) (hd S hs)

theorem conjecture_iff : Erdos128Conjecture ↔ SparseHalfBound 1 50 := by
  rw [← rational_iff]
  simp only [Erdos128Conjecture, Erdos128RationalBound, one_mul]

theorem half_iff (n s : ℕ) : 2 * s + 1 ≥ n ↔ n / 2 ≤ s := by omega

variable {V : Type} [Fintype V] (G : SimpleGraph V)

def Good (p q : ℕ) : Prop :=
  ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
    q * (G.induce S).edgeSet.ncard ≤ p * Fintype.card V ^ 2

theorem Good.witness {G : SimpleGraph V} {p q : ℕ} (h : Good G p q) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      q * (G.induce S).edgeSet.ncard ≤ p * Fintype.card V ^ 2 := by
  obtain ⟨S, hs, he⟩ := h
  exact ⟨S, by omega, he⟩

private theorem budget_mono {p q p' q' e N : ℕ} (hq : 0 < q)
    (h : p * q' ≤ p' * q) (he : q * e ≤ p * N) : q' * e ≤ p' * N := by
  apply (Nat.mul_le_mul_left_iff hq).mp
  calc
    q * (q' * e) = q' * (q * e) := mul_left_comm _ _ _
    _ ≤ q' * (p * N) := Nat.mul_le_mul_left _ he
    _ = p * q' * N := by rw [← mul_assoc, mul_comm q' p]
    _ ≤ p' * q * N := Nat.mul_le_mul_right _ h
    _ = q * (p' * N) := by rw [mul_comm p' q, mul_assoc]

theorem Good.mono {G : SimpleGraph V} {p q p' q' : ℕ} (hg : Good G p q)
    (hq : 0 < q) (h : p * q' ≤ p' * q) : Good G p' q' := by
  obtain ⟨S, hs, he⟩ := hg
  exact ⟨S, hs, budget_mono hq h he⟩

theorem SparseHalfBound.mono {p q p' q' : ℕ} (hb : SparseHalfBound p q)
    (hq : 0 < q) (h : p * q' ≤ p' * q) : SparseHalfBound p' q' := by
  intro W _ H ht
  obtain ⟨S, hs, he⟩ := hb W H ht
  exact ⟨S, hs, budget_mono hq h he⟩

/-- Ordered bilinear form. Dividing its diagonal by two counts each edge once. -/
def pairCost (x y : V → ℚ) := ∑ i, ∑ j, x i * (arc G i j * y j)
def cost (x : V → ℚ) := pairCost G x x / 2
def mark (S : Finset V) (v : V) : ℚ := if v ∈ S then 1 else 0

lemma mass_mark (S : Finset V) : ∑ i, mark S i = (#S : ℚ) := by
  simp [mark]

omit [Fintype V] in
lemma mark_box (S : Finset V) (v : V) : 0 ≤ mark S v ∧ mark S v ≤ 1 := by
  unfold mark; split <;> norm_num

lemma pair_symm (x y : V → ℚ) : pairCost G x y = pairCost G y x := by
  unfold pairCost
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [arc_symm]
  ring

lemma pair_add (x z y : V → ℚ) :
    pairCost G (fun v => x v + z v) y = pairCost G x y + pairCost G z y := by
  simp only [pairCost, add_mul, sum_add_distrib]

lemma pair_scale (r : ℚ) (x y : V → ℚ) :
    pairCost G (fun v => r * x v) y = r * pairCost G x y := by
  simp only [pairCost, mul_sum, mul_assoc]

lemma cost_scale (r : ℚ) (x : V → ℚ) :
    cost G (fun v => r * x v) = r ^ 2 * cost G x := by
  unfold cost
  rw [pair_scale, pair_symm, pair_scale]
  ring

lemma cost_add (x z : V → ℚ) :
    cost G (fun v => x v + z v) = cost G x + pairCost G z x + cost G z := by
  unfold cost
  rw [pair_add, pair_symm G x, pair_add, pair_symm G z (fun v => x v + z v),
    pair_add, pair_symm G x z]
  ring

lemma pair_mark (S T : Finset V) :
    pairCost G (mark S) (mark T) = ∑ v ∈ S, deg G T v := by
  simp only [pairCost, ← mul_sum]
  simp only [mark, deg, ite_mul, mul_ite, one_mul, zero_mul,
    mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]

lemma cost_mark (S : Finset V) : cost G (mark S) = edges G S := by
  rw [cost, pair_mark, edges]

lemma cost_mono {x y : V → ℚ} (hx : ∀ v, 0 ≤ x v) (h : ∀ v, x v ≤ y v) :
    cost G x ≤ cost G y := by
  unfold cost pairCost
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) (by norm_num)
  exact mul_le_mul (h i) (mul_le_mul_of_nonneg_left (h j) (arc_nonneg G i j))
    (mul_nonneg (arc_nonneg G i j) (hx j)) ((hx i).trans (h i))

lemma cost_nonneg {x : V → ℚ} (hx : ∀ v, 0 ≤ x v) : 0 ≤ cost G x := by
  simpa [cost, pairCost] using cost_mono G (x := fun _ => 0) (fun _ => le_rfl) hx

/-! ### Two-coordinate compression -/

def bump (i : V) (t : ℚ) (v : V) := if v = i then t else 0
def slope (x : V → ℚ) (i : V) := ∑ j, arc G i j * x j

lemma pair_bump (i : V) (t : ℚ) (x : V → ℚ) :
    pairCost G (bump i t) x = t * slope G x i := by
  simp [pairCost, ← mul_sum, bump, ite_mul, slope]

lemma cost_bump (i : V) (t : ℚ) (x : V → ℚ) :
    cost G (fun v => x v + bump i t v) = cost G x + t * slope G x i := by
  rw [cost_add, pair_bump, cost, cost, pair_bump]
  simp [slope, bump, mul_ite]

def shift (x : V → ℚ) (i j : V) (t : ℚ) (v : V) := x v + bump i t v + bump j (-t) v

lemma cost_shift (x : V → ℚ) (i j : V) (t : ℚ) :
    cost G (shift x i j t) =
      cost G x + t * (slope G x i - slope G x j) - arc G i j * t ^ 2 := by
  unfold shift
  rw [cost_bump, cost_bump]
  simp only [slope, mul_add, sum_add_distrib, bump, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, ↓reduceIte, arc_symm G j i]
  ring

def interior (x : V → ℚ) := univ.filter fun v => 0 < x v ∧ x v < 1

lemma compress_step (x : V → ℚ) (hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    {i j : V} (hi : i ∈ interior x) (hj : j ∈ interior x)
    (hne : i ≠ j) (hd : slope G x i ≤ slope G x j) :
    ∃ y : V → ℚ, (∀ v, 0 ≤ y v ∧ y v ≤ 1) ∧ (∑ v, y v) = ∑ v, x v ∧
      (∀ v, x v = 0 → y v = 0) ∧ cost G y ≤ cost G x ∧ #(interior y) < #(interior x) := by
  have h1 := (mem_filter.mp hi).2
  have h2 := (mem_filter.mp hj).2
  let t := min (1 - x i) (x j)
  have ht : 0 ≤ t := le_min (by linarith [h1.2]) (hx j).1
  have hu : t ≤ 1 - x i := min_le_left _ _
  have hv : t ≤ x j := min_le_right _ _
  let y := shift x i j t
  have yi : y i = x i + t := by simp [y, shift, bump, hne]
  have yj : y j = x j - t := by simp [y, shift, bump, hne.symm, sub_eq_add_neg]
  have yo (v : V) (a : v ≠ i) (b : v ≠ j) : y v = x v := by simp [y, shift, bump, a, b]
  refine ⟨y, ?_, ?_, ?_, ?_, card_lt_card ⟨?_, ?_⟩⟩
  · intro v
    by_cases a : v = i
    · subst v; rw [yi]; constructor <;> linarith [h1.1]
    by_cases b : v = j
    · subst v; rw [yj]; constructor <;> linarith [h2.2]
    rw [yo v a b]
    exact hx v
  · simp [y, shift, sum_add_distrib, bump]
  · intro v hv0
    rw [yo v (by rintro rfl; linarith [h1.1]) (by rintro rfl; linarith [h2.1]), hv0]
  · unfold y
    rw [cost_shift]
    exact (sub_le_self _ (mul_nonneg (arc_nonneg G i j) (sq_nonneg _))).trans
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hd)))
  · intro v h
    by_cases a : v = i
    · exact a ▸ hi
    by_cases b : v = j
    · exact b ▸ hj
    simpa [interior, yo v a b] using h
  · intro h
    have h3 := (mem_filter.mp (h hi)).2.2
    have h4 := (mem_filter.mp (h hj)).2.1
    rcases le_total (1 - x i) (x j) with hh|hh
    · have : t = 1 - x i := min_eq_left hh
      linarith
    · have : t = x j := min_eq_right hh
      linarith

/-- Pairwise exchanges stop when at most one coordinate is strictly fractional. -/
theorem compress (x : V → ℚ) (hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1) :
    ∃ y : V → ℚ, (∀ v, 0 ≤ y v ∧ y v ≤ 1) ∧ (∑ v, y v) = ∑ v, x v ∧
      (∀ v, x v = 0 → y v = 0) ∧ cost G y ≤ cost G x ∧
      ∀ i ∈ interior y, ∀ j ∈ interior y, i = j := by
  by_cases h : ∀ i ∈ interior x, ∀ j ∈ interior x, i = j
  · exact ⟨x, hx, rfl, fun _ => id, le_rfl, h⟩
  push Not at h
  obtain ⟨i, hi, j, hj, hne⟩ := h
  obtain ⟨y, hy, hm, hz, hc, hlt⟩ := (le_total (slope G x i) (slope G x j)).elim
    (compress_step G x hx hi hj hne) (compress_step G x hx hj hi hne.symm)
  obtain ⟨z, hzb, hzm, hzz, hzc, hzi⟩ := compress y hy
  exact ⟨z, hzb, hzm.trans hm, fun v hv => hzz v (hz v hv), hzc.trans hc, hzi⟩
termination_by #(interior x)

theorem round_down (k : ℕ) (x : V → ℚ)
    (hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm : (k : ℚ) ≤ ∑ v, x v) :
    ∃ S : Set V, S.ncard = k ∧ S ⊆ {v | x v ≠ 0} ∧
      ((G.induce S).edgeSet.ncard : ℚ) ≤ cost G x := by
  obtain ⟨y, hy, hmass, hz, hc, hi⟩ := compress G x hx
  let A := univ.filter fun v => y v = 1
  have ha (v : V) : v ∈ A ↔ y v = 1 := by simp [A]
  have he (v : V) (h : v ∉ interior y) : y v = mark A v := by
    unfold mark
    by_cases hv : v ∈ A
    · simp [hv, (ha v).mp hv]
    rw [ite_eq_right hv]
    have hv' := mt (ha v).mpr hv
    simp only [interior, mem_filter, mem_univ, true_and] at h
    exact le_antisymm (le_of_not_gt fun h0 => h ⟨h0, lt_of_le_of_ne (hy v).2 hv'⟩) (hy v).1
  have hlt : ∑ v, y v < (#A : ℚ) + 1 := by
    rw [← mass_mark]
    by_cases hn : (interior y).Nonempty
    · obtain ⟨i, hi'⟩ := hn
      have ht : ∑ v, y v = ∑ v, (mark A v + bump i (y i) v) := by
        refine sum_congr rfl fun v _ => ?_
        by_cases hv : v = i
        · subst v
          have hn' := mt (ha i).mp (ne_of_lt (mem_filter.mp hi').2.2)
          simp [mark, hn', bump]
        rw [he v (fun h => hv (hi _ h _ hi'))]
        simp [bump, hv]
      rw [ht, sum_add_distrib]
      simp [bump, (mem_filter.mp hi').2.2]
    · rw [sum_congr (s₁ := univ) (s₂ := univ) (f := y) (g := mark A) rfl
        (fun v _ => he v (fun h => hn ⟨v,h⟩))]
      linarith
  have hk : k < #A + 1 := by
    have : (k : ℚ) < #A + 1 := by linarith
    exact_mod_cast this
  obtain ⟨S, hs, hS⟩ := exists_subset_card_eq (Nat.le_of_lt_succ hk)
  refine ⟨↑S, (Set.ncard_coe_finset S).trans hS, ?_, ?_⟩
  · intro v hv h0
    exact one_ne_zero (((ha v).mp (hs hv)).symm.trans (hz v h0))
  · rw [← edges_eq, ← cost_mark]
    refine le_trans (cost_mono G (fun v => (mark_box S v).1) ?_) hc
    intro v
    by_cases hv : v ∈ S
    · simp [mark, hv, (ha v).mp (hs hv)]
    simpa [mark, hv] using (hy v).1

theorem round_half (x : V → ℚ) (hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (hm : (Fintype.card V : ℚ) ≤ 2 * ∑ v, x v) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧ 2 * S.ncard + 1 ≥ Fintype.card V ∧
      ((G.induce S).edgeSet.ncard : ℚ) ≤ cost G x := by
  have h : 2 * ((Fintype.card V / 2 : ℕ) : ℚ) ≤ Fintype.card V := by
    exact_mod_cast (show 2 * (Fintype.card V / 2) ≤ Fintype.card V by omega)
  obtain ⟨S, hs, _, he⟩ := round_down G (Fintype.card V / 2) x hx (by linarith)
  exact ⟨S, hs, by omega, he⟩

theorem good_of_fractional (p q : ℕ) (x : V → ℚ)
    (hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (hm : (Fintype.card V : ℚ) ≤ 2 * ∑ v, x v)
    (hc : (q : ℚ) * cost G x ≤ (p : ℚ) * (Fintype.card V : ℚ)^2) : Good G p q := by
  obtain ⟨S, hs, _, he⟩ := round_half G x hx hm
  refine ⟨S, hs, ?_⟩
  exact_mod_cast (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℚ) q)).trans hc

theorem pullback_free {V W : Type} {G : SimpleGraph V} {k : ℕ}
    (f : W → V) (ht : G.CliqueFree k) :
    (SimpleGraph.comap f G).CliqueFree k := by
  intro s hs
  apply ht (s.image f)
  constructor
  · intro a ha b hb hab
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    exact hs.isClique hi hj (fun hij => hab (congrArg f hij))
  · rw [card_image_of_injOn, hs.card_eq]
    intro i hi j hj he
    by_contra hij
    have ha : G.Adj (f i) (f j) := hs.isClique hi hj hij
    exact ha.ne he

def blowup (m : ℕ) := SimpleGraph.comap (Prod.fst : V × Fin m → V) G

omit [Fintype V] in
theorem blowup_free (m : ℕ) (ht : G.CliqueFree 3) : (blowup G m).CliqueFree 3 :=
  pullback_free _ ht

def fiberMass {m : ℕ} (x : V × Fin m → ℚ) (v : V) := ∑ i, x (v,i)

theorem blowup_cost {m : ℕ} (x : V × Fin m → ℚ) :
    cost (blowup G m) x = cost G (fiberMass x) := by
  unfold cost pairCost
  simp only [Fintype.sum_prod_type, fiberMass]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  rfl

def fiberMean {m : ℕ} (x : V × Fin m → ℚ) (v : V) := fiberMass x v / m

theorem blowup_mean {m : ℕ} (hm : 0 < m) (x : V × Fin m → ℚ)
    (hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1) :
    (∀ v, 0 ≤ fiberMean x v ∧ fiberMean x v ≤ 1) ∧
    (∑ v, x v) = m * ∑ v, fiberMean x v ∧
    cost (blowup G m) x = (m : ℚ)^2 * cost G (fiberMean x) := by
  have hm' : 0 < (m : ℚ) := by exact_mod_cast hm
  have h v : (m : ℚ) * fiberMean x v = fiberMass x v := mul_div_cancel₀ _ hm'.ne'
  refine ⟨fun v => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact div_nonneg (sum_nonneg fun i _ => (hx (v,i)).1) hm'.le
  · rw [fiberMean, div_le_iff₀ hm', one_mul]
    simpa [fiberMass] using (sum_le_sum (s := (univ : Finset (Fin m))) fun i _ => (hx (v,i)).2)
  · rw [mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun v _ => (h v).symm
  · rw [blowup_cost, ← cost_scale, funext h]

theorem blowup_lift (m : ℕ) (x : V → ℚ) :
    (∑ v : V × Fin m, x v.1) = m * ∑ v, x v ∧
    cost (blowup G m) (fun v => x v.1) = (m : ℚ)^2 * cost G x := by
  constructor
  · simp [Fintype.sum_prod_type, mul_sum]
  · rw [blowup_cost, ← cost_scale]
    congr 1
    funext v
    simp [fiberMass]

/-- The integer half of any nonempty uniform blow-up pulls back without loss,
even when the original order and the multiplicity are both odd. -/
theorem blowup_round {m : ℕ} (hm : 0 < m) (S : Set (V × Fin m))
    (hs : 2 * S.ncard + 1 ≥ Fintype.card (V × Fin m)) :
    ∃ T : Set V, T.ncard = Fintype.card V / 2 ∧
      m ^ 2 * (G.induce T).edgeSet.ncard ≤ ((blowup G m).induce S).edgeSet.ncard := by
  obtain ⟨hb, he, hc⟩ := blowup_mean G hm (mark S.toFinset) (mark_box _)
  rw [mass_mark, Set.toFinset_card, Set.fintypeCard_eq_ncard] at he
  rw [cost_mark, edges_eq, Set.coe_toFinset] at hc
  rw [Fintype.card_prod, Fintype.card_fin] at hs
  have hk : m * (Fintype.card V / 2) ≤ S.ncard := by
    have h := Nat.mul_le_mul_right m (show 2 * (Fintype.card V / 2) ≤ Fintype.card V by omega)
    rw [mul_assoc, mul_comm _ m] at h
    omega
  have hm' : 0 < (m : ℚ) := by exact_mod_cast hm
  obtain ⟨T, ht, _, hd⟩ := round_down G (Fintype.card V / 2) _ hb
    ((mul_le_mul_iff_right₀ hm').mp (he ▸ (by exact_mod_cast hk : (m : ℚ) *
      ((Fintype.card V / 2 : ℕ) : ℚ) ≤ S.ncard)))
  refine ⟨T, ht, ?_⟩
  have h := mul_le_mul_of_nonneg_left hd (sq_nonneg (m : ℚ))
  rw [← hc] at h
  exact_mod_cast h

/-- The allowed additive error is strictly less than one original edge unit
after clearing the denominator. -/
theorem blowup_transfer_gap {m p q : ℕ} (hm : 0 < m) (S : Set (V × Fin m))
    (hs : 2 * S.ncard + 1 ≥ Fintype.card (V × Fin m))
    (he : q * ((blowup G m).induce S).edgeSet.ncard <
      p * Fintype.card (V × Fin m) ^ 2 + m ^ 2) : Good G p q := by
  obtain ⟨T, ht, hc⟩ := blowup_round G hm S hs
  refine ⟨T, ht, Nat.le_of_lt_succ ?_⟩
  apply (Nat.mul_lt_mul_left (pow_pos hm 2)).mp
  rw [Fintype.card_prod, Fintype.card_fin] at he
  calc
    _ = q * (m ^ 2 * (G.induce T).edgeSet.ncard) := by ring
    _ ≤ _ := Nat.mul_le_mul_left q hc
    _ < _ := he
    _ = _ := by rw [Nat.succ_eq_add_one]; ring

theorem blowup_transfer {m p q : ℕ} (hm : 0 < m) (S : Set (V × Fin m))
    (hs : 2 * S.ncard + 1 ≥ Fintype.card (V × Fin m))
    (he : q * ((blowup G m).induce S).edgeSet.ncard ≤
      p * Fintype.card (V × Fin m) ^ 2) : Good G p q :=
  blowup_transfer_gap G hm S hs (lt_of_le_of_lt he (Nat.lt_add_of_pos_right (pow_pos hm _)))

theorem sparseHalfBound_transfer (p q : ℕ)
    (cert : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), H.CliqueFree 3 →
      ∃ m : ℕ, 0 < m ∧ ∃ S : Set (W × Fin m),
        2 * S.ncard + 1 ≥ Fintype.card (W × Fin m) ∧
        q * ((blowup H m).induce S).edgeSet.ncard <
          p * Fintype.card (W × Fin m) ^ 2 + m ^ 2) : SparseHalfBound p q := by
  intro W _ H ht
  obtain ⟨_, hm, S, hs, he⟩ := cert W H ht
  exact (blowup_transfer_gap H hm S hs he).witness

/-- Exact rational half mass, with the same unnormalized edge budget. -/
def FractionalGood (p q : ℕ) : Prop :=
  ∃ x : V → ℚ, (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧
    2 * (∑ v, x v) = Fintype.card V ∧ q * cost G x ≤ p * (Fintype.card V : ℚ)^2

theorem FractionalGood.good {G : SimpleGraph V} {p q : ℕ} (h : FractionalGood G p q) :
    Good G p q := by
  obtain ⟨x,hx,hm,hc⟩ := h
  exact good_of_fractional G p q x hx hm.ge hc

theorem fractional_blowup_iff (p q m : ℕ) (hm : 0 < m) :
    FractionalGood (blowup G m) p q ↔ FractionalGood G p q := by
  have hp : (0 : ℚ) < m := by exact_mod_cast hm
  have hcard : (Fintype.card (V × Fin m) : ℚ) = Fintype.card V * (m : ℚ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  constructor
  · rintro ⟨x,hx,ht,hc⟩
    obtain ⟨hb,he,hf⟩ := blowup_mean G hm x hx
    refine ⟨fiberMean x,hb,?_,?_⟩
    · rw [he, hcard] at ht
      apply mul_left_cancel₀ hp.ne'
      linarith
    · rw [hf, hcard] at hc
      apply (mul_le_mul_iff_right₀ (pow_pos hp 2)).mp
      linarith only [hc]
  · rintro ⟨x,hx,ht,hc⟩
    obtain ⟨he,hf⟩ := blowup_lift G m x
    refine ⟨fun v => x v.1,fun v => hx v.1,?_,?_⟩
    · rw [he, hcard, mul_left_comm, ht, mul_comm]
    · rw [hf, hcard]
      linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg (m : ℚ))]

/-- At odd orders integer and fractional feasibility can differ. Universally
they agree, by applying the integer statement at twice the original order. -/
theorem sparseHalfBound_iff_fractional (p q : ℕ) :
    SparseHalfBound p q ↔ ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      H.CliqueFree 3 → FractionalGood H p q := by
  constructor
  · intro h W _ H ht
    let J := blowup H 2
    obtain ⟨S, hs, he⟩ := h _ J (blowup_free H 2 ht)
    apply (fractional_blowup_iff H p q 2 (by decide)).mp
    have hsize : Fintype.card (W × Fin 2) = Fintype.card W * 2 := by simp
    rw [hsize] at hs
    have hk : Fintype.card W ≤ #S.toFinset := by
      rw [Set.toFinset_card, Set.fintypeCard_eq_ncard]
      omega
    obtain ⟨T, hT, _, hc⟩ := round_down J (Fintype.card W) (mark S.toFinset) (mark_box _)
      (by rw [mass_mark]; exact_mod_cast hk)
    rw [cost_mark, edges_eq, Set.coe_toFinset] at hc
    refine ⟨mark T.toFinset, mark_box _, ?_, ?_⟩
    · rw [mass_mark, Set.toFinset_card, Set.fintypeCard_eq_ncard, hT, hsize]
      push_cast
      ring
    · rw [cost_mark, edges_eq, Set.coe_toFinset]
      have h := (Nat.mul_le_mul_left q (show (J.induce T).edgeSet.ncard ≤
        (J.induce S).edgeSet.ncard by exact_mod_cast hc)).trans he
      exact_mod_cast h
  · intro h W _ H ht
    exact (h W H ht).good.witness

end Erdos128
