import Erdos128.HighDensityIndep
import Erdos128.LowDensity

/-!
# An exact sparse half just below density 1/5

Finite stability argument of §6.3 of `docs/strategy_astra_xhigh.md`,
strengthened to 1999/10000. Sizes and degrees are unnormalized rationals.

* Under the strict independence cap, the sum of the losses 2n/5 - d(v)
  is at most n²/5000. We find a pentagon above the degree cutoff 159n/400.
* The initial classes use two neighbors on that pentagon and a lower
  cutoff 9n/25. Extending the coloring to every vertex above this second
  cutoff reduces the exceptional set from at most 7n/400 to at most n/200.
* A contact is the set of a vertex's neighbors in one core class.
  The loss bound controls simultaneous contacts in consecutive classes.
  This gives both a label for each exception and the estimates in `Core.budget`.
* One orientation of the ten halves suffices. In the sum over these five
  choices we charge each bad edge at least once and credit each missing
  edge at most once. The template imbalance is a sum of squares.

The independent-set branch includes n = 0. Only the strict-cap branch
uses positivity of n. We round the fractional half down once, at the end.
-/

open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace Erdos128
namespace Pentagon

private abbrev I := ZMod 5

/-- The two intended neighbor classes of i. -/
private abbrev linked (i j : I) := j = i-1 ∨ j = i+1

private lemma flip : ∀ i j : I, linked i j → linked j i := by decide

private lemma common : ∀ i j : I, ¬linked i j → ∃ k, linked i k ∧ linked j k := by
  decide

/-- Every independent set of indices fits in one open neighborhood,
including the empty set and singletons. -/
private lemma cover (P : I → Prop) (h : ∀ i j, P i → P j → ¬linked i j) :
    ∃ i, ∀ j, P j → linked i j := by
  by_cases hp : ∃ i, P i
  · obtain ⟨i,hi⟩ := hp
    by_cases hk : P (i+2)
    · have H : ∀ a b : I, ¬linked a b → ¬linked (a+2) b → linked (a+1) b := by decide
      exact ⟨i+1, fun j hj => H i j (h i j hi hj) (h _ j hk hj)⟩
    have H : ∀ a b : I, ¬linked a b → b ≠ a+2 → linked (a-1) b := by decide
    exact ⟨i-1, fun j hj => H i j (h i j hi hj) (fun e => hk (e ▸ hj))⟩
  exact ⟨0,fun j hj => (hp ⟨j,hj⟩).elim⟩

private lemma five (f : I → ℚ) (i : I) :
    ∑ j, f j = f i + f (i+1) + f (i+2) + f (i-2) + f (i-1) := by
  have h : ∀ i : I, (univ : Finset I) = {i,i+1,i+2,i-2,i-1} := by decide
  have hn : ∀ i : I, i ∉ ({i+1,i+2,i-2,i-1} : Finset I) ∧
      i+1 ∉ ({i+2,i-2,i-1} : Finset I) ∧ i+2 ∉ ({i-2,i-1} : Finset I) ∧
      i-2 ∉ ({i-1} : Finset I) := by decide
  obtain ⟨a,b,c,d⟩ := hn i
  rw [h i, sum_insert a, sum_insert b, sum_insert c, sum_insert d, sum_singleton]
  ring

private lemma sum_linked (i : I) (f : I → ℚ) :
    (∑ j, if linked i j then f j else 0) = f (i-1) + f (i+1) := by
  rw [← sum_filter, show univ.filter (linked i) = {i-1,i+1} from
    (show ∀ i : I, univ.filter (linked i) = {i-1,i+1} by decide) i,
    sum_pair ((show ∀ i : I, i-1 ≠ i+1 by decide) i)]

variable {V : Type} [Fintype V] (G : SimpleGraph V)
local notation "N" => (Fintype.card V : ℚ)

omit [Fintype V] in
private lemma disjoint_degrees (ht : G.CliqueFree 3) (S : Finset V) {v w : V}
    (h : G.Adj v w) : deg G S v + deg G S w ≤ #S := by
  have hd : Disjoint (near G S v) (near G S w) := by
    refine disjoint_left.mpr fun u hu hu' => ?_
    exact G.isIndepSet_neighborSet_of_triangleFree ht u
      (mem_filter.mp hu).2.symm (mem_filter.mp hu').2.symm h.ne h
  have hs : near G S v ∪ near G S w ⊆ S :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  rw [deg_card, deg_card, ← Nat.cast_add, ← card_union_of_disjoint hd]
  exact_mod_cast card_le_card hs

omit [Fintype V] in
private lemma deg_bound (S : Finset V) (v : V) : deg G S v ≤ #S := by
  rw [deg_card]
  exact_mod_cast card_filter_le S (G.Adj v)

private lemma split_size (S : Finset V) : (#S : ℚ) + #Sᶜ = N := by
  exact_mod_cast card_add_card_compl S

private lemma restrict_deg (S : Finset V) (v : V) :
    deg G univ v ≤ deg G S v + #Sᶜ := by
  unfold deg
  rw [← sum_add_sum_compl S]
  exact add_le_add le_rfl (deg_bound G _ _)

private def high (d : ℚ) := univ.filter fun v => d*N ≤ deg G univ v

private def loss (v : V) := 2/5*N - deg G univ v

/-- Every vertex contributes nonnegative degree loss. The total is at most
n²/5000, so this also bounds the loss on any subset, without any rounding. -/
private lemma limited (ht : G.CliqueFree 3) (ha : (G.indepNum : ℚ) < 2/5*N)
    (he : 1999*N^2 ≤ 10000*(G.edgeSet.ncard : ℚ)) (U : Finset V) (d : ℚ)
    (h : ∀ v ∈ U, d*N ≤ loss G v) : d*#U ≤ N/5000 := by
  have hn : 0 < N := by linarith [Nat.cast_nonneg (α := ℚ) G.indepNum]
  have hp (v : V) : 0 ≤ loss G v := by
    unfold loss
    rw [sub_nonneg, deg_card]
    exact le_trans (by exact_mod_cast (near_indep G ht univ v).card_le_indepNum) ha.le
  have hu := (sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg (subset_univ U)
    (fun v _ _ => hp v))
  simp only [loss, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, deg, arc_sum] at hu
  apply (mul_le_mul_iff_left₀ hn).mp
  linarith only [hu, he]

private lemma discarded (ht : G.CliqueFree 3) (ha : (G.indepNum : ℚ) < 2/5*N)
    (he : 1999*N^2 ≤ 10000*(G.edgeSet.ncard : ℚ)) (d : ℚ) :
    (2/5-d)*#(high G d)ᶜ ≤ N/5000 := by
  apply limited G ht ha he
  intro v hv
  have h : deg G univ v < d*N :=
    lt_of_not_ge fun e => mem_compl.mp hv (mem_filter.mpr ⟨mem_univ _,e⟩)
  unfold loss
  linarith only [h]

/-- With root a in H, vertices of H not reached in two steps have
more than half of H ∖ N(a) as neighbors. They form an independent set.
The vertices reached in two steps therefore contain an edge. -/
private lemma pentagon (ht : G.CliqueFree 3) (ha : (G.indepNum : ℚ) < 2/5*N)
    (hh : (#(high G (159/400))ᶜ : ℚ) ≤ 2/25*N) :
    ∃ z : I → V, (∀ i, 159/400*N ≤ deg G univ (z i)) ∧
      ∀ i j, linked i j → G.Adj (z i) (z j) := by
  let H := high G (159/400)
  have hn : 0 < N := by linarith [Nat.cast_nonneg (α := ℚ) G.indepNum]
  have hH : 23/25*N ≤ #H := by linarith [split_size H]
  obtain ⟨a,ha'⟩ := card_pos.mp (show 0 < #H by
    exact_mod_cast (show (0 : ℚ) < #H by linarith))
  let B := near G H a
  have hB : B ⊆ H := filter_subset _ _
  let C := H.filter fun v => ¬ ∃ b ∈ B, G.Adj v b
  have hc : G.IsIndepSet ↑C := by
    apply heavy_independent G ht (H \ B)
    intro v hv
    have he : near G (H \ B) v = near G H v := by
      ext b
      simp only [near, mem_filter, mem_sdiff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,
        fun h => ⟨⟨h.1,fun hb => (mem_filter.mp hv).2 ⟨b,hb,h.2⟩⟩,h.2⟩⟩
    rw [deg_card, he, ← deg_card, card_sdiff_of_subset hB, Nat.cast_sub (card_le_card hB)]
    have hb : 159/400*N ≤ #B + (#Hᶜ : ℚ) := by
      have hh' : 159/400*N ≤ deg G univ a := (mem_filter.mp ha').2
      have hr := restrict_deg G H a
      rw [deg_card G H] at hr
      exact hh'.trans hr
    have hv' : 159/400*N ≤ deg G univ v := (mem_filter.mp (mem_filter.mp hv).1).2
    linarith only [hb, hv', restrict_deg G H v, split_size H, hh, hn]
  have hnI : ¬G.IsIndepSet ↑(H \ C) := by
    intro hi
    have hs := card_le_card (show C ⊆ H from filter_subset _ _)
    have hsize := hi.card_le_indepNum
    rw [card_sdiff_of_subset (show C ⊆ H from filter_subset _ _)] at hsize
    have hsum : #H ≤ G.indepNum + G.indepNum := by
      have := hc.card_le_indepNum
      omega
    have : (#H : ℚ) ≤ G.indepNum + (G.indepNum : ℚ) := by exact_mod_cast hsum
    linarith
  rw [isIndepSet_iff, Set.Pairwise] at hnI
  push Not at hnI
  obtain ⟨v,hv,w,hw,_,hvw⟩ := hnI
  have step (x : V) (hx : x ∈ H \ C) : ∃ b ∈ B, G.Adj x b :=
    by_contra fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  obtain ⟨b,hb,hvb⟩ := step v hv
  obtain ⟨c,hc',hwc⟩ := step w hw
  let z : I → V := fun i => if i = 0 then a else if i = 1 then b else
    if i = 2 then v else if i = 3 then w else c
  have cases5 : ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have hz (i : I) : G.Adj (z i) (z (i+1)) := by
    have hab : G.Adj a b := (mem_filter.mp hb).2
    have hac : G.Adj a c := (mem_filter.mp hc').2
    rcases cases5 i with rfl|rfl|rfl|rfl|rfl <;>
      simp (config := {decide := true}) [z, hab, hvb.symm, hvw, hwc, hac.symm]
  refine ⟨z, fun i => ?_, fun i j hij => ?_⟩
  · have hzH : z i ∈ H := by
      unfold z
      split_ifs <;> first | exact ha' | exact hB hb | exact (mem_sdiff.mp hv).1 |
        exact (mem_sdiff.mp hw).1 | exact hB hc'
    exact (mem_filter.mp hzH).2
  rcases hij with rfl|rfl
  · simpa using (hz (i-1)).symm
  exact hz i

/-- A partial coloring. Outside S the labels are immaterial until assignment. -/
private structure Core (S : Finset V) (c : V → I) (x : ℚ) : Prop where
  small : (#Sᶜ : ℚ) ≤ x*N
  dense : ∀ v ∈ S, 9/25*N ≤ deg G univ v
  hom : ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → linked (c v) (c w)

private lemma getCore (ht : G.CliqueFree 3) (ha : (G.indepNum : ℚ) < 2/5*N)
    (he : 1999*N^2 ≤ 10000*(G.edgeSet.ncard : ℚ)) :
    ∃ S c, Core G S c (7/400) := by
  have hh : (#(high G (159/400))ᶜ : ℚ) ≤ 2/25*N := by
    linarith only [discarded G ht ha he (159/400)]
  have hl : (#(high G (9/25))ᶜ : ℚ) ≤ N/200 := by
    linarith only [discarded G ht ha he (9/25)]
  obtain ⟨z,hz,hlink⟩ := pentagon G ht ha hh
  have cov (v : V) : ∃ i, ∀ j, G.Adj v (z j) → linked i j := by
    apply cover
    intro i j hi hj hij
    have e := hlink i j hij
    exact G.isIndepSet_neighborSet_of_triangleFree ht v hi hj e.ne e
  choose c hc using cov
  let H := high G (9/25)
  let S := H.filter fun v => ∀ j, linked (c v) j → G.Adj v (z j)
  refine ⟨S,c,?_,?_,?_⟩
  · have hb (v : V) :
        ∑ j, arc G v (z j) ≤ 1 + mark S v + mark Hᶜ v := by
      have eq : ∑ j, arc G v (z j) =
          arc G v (z (c v-1)) + arc G v (z (c v+1)) := by
        rw [← sum_linked (c v) (fun j => arc G v (z j))]
        refine sum_congr rfl fun j _ => ?_
        split
        · rfl
        · rename_i h
          exact ite_eq_right (fun e => h (hc v j e))
      rw [eq]
      by_cases a : G.Adj v (z (c v-1)) <;> by_cases b : G.Adj v (z (c v+1))
      · have h : v ∈ S ∨ v ∈ Hᶜ := by
          by_cases h' : v ∈ H
          · exact .inl (mem_filter.mpr ⟨h',fun j hj => by rcases hj with rfl|rfl <;> assumption⟩)
          exact .inr (mem_compl.mpr h')
        simp only [arc, ite_eq_left a, ite_eq_left b]
        rcases h with h|h
        · rw [show mark S v = 1 from ite_eq_left h]
          linarith [(mark_box Hᶜ v).1]
        rw [show mark Hᶜ v = 1 from ite_eq_left h]
        linarith [(mark_box S v).1]
      all_goals
        simp only [arc, a, b, ↓reduceIte]
        linarith [(mark_box S v).1, (mark_box Hᶜ v).1]
    have hu := sum_le_sum (s := univ) (fun v _ => hb v)
    rw [sum_comm] at hu
    have h₁ : (∑ j : I, 159/400*N) ≤ ∑ j, ∑ v, arc G v (z j) := by
      refine sum_le_sum fun j _ => ?_
      simp_rw [fun v => arc_symm G v (z j)]
      exact hz j
    have h₂ := h₁.trans hu
    simp only [sum_add_distrib, sum_const, card_univ, show Fintype.card I = 5 by decide,
      nsmul_eq_mul, mass_mark, Nat.cast_ofNat] at h₂
    linarith only [h₂, hl, split_size S]
  · exact fun v hv => (mem_filter.mp (mem_filter.mp hv).1).2
  · intro v hv w hw e
    by_contra h
    obtain ⟨k,hk,hl'⟩ := common _ _ h
    exact G.isIndepSet_neighborSet_of_triangleFree ht (z k)
      ((mem_filter.mp hv).2 k hk).symm ((mem_filter.mp hw).2 k hl').symm e.ne e

private def part (S : Finset V) (c : V → I) (i : I) := S.filter fun v => c v = i

private def mass (S : Finset V) (c : V → I) (i : I) : ℚ := #(part S c i)

omit [Fintype V] in
private lemma by_parts (S : Finset V) (c : V → I) (f : I → V → ℚ) :
    ∑ v ∈ S, f (c v) v = ∑ i, ∑ v ∈ part S c i, f i v := by
  rw [← sum_fiberwise S c (fun v => f (c v) v)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]

omit [Fintype V] in
private lemma total (S : Finset V) (c : V → I) : ∑ i, mass S c i = #S := by
  simpa [mass, part] using sum_fiberwise S c (fun _ => (1 : ℚ))

variable {G} {x : ℚ} {S : Finset V} {c : V → I}

/-- The two parts around each index form an independent set. -/
private lemma Core.pair (A : Core G S c x) (ha : (G.indepNum : ℚ) < 2/5*N) (i : I) :
    mass S c (i-1) + mass S c (i+1) ≤ 2/5*N := by
  let T := S.filter fun v => linked i (c v)
  have hi : G.IsIndepSet ↑T := by
    intro v hv w hw _ e
    obtain ⟨hv',h₁⟩ := mem_filter.mp hv
    obtain ⟨hw',h₂⟩ := mem_filter.mp hw
    have h : ∀ i j k : I, linked i j → linked i k → ¬linked j k := by decide
    exact h _ _ _ h₁ h₂ (A.hom v hv' w hw' e)
  have he : mass S c (i-1) + mass S c (i+1) = (#T : ℚ) := by
    rw [← sum_linked i (mass S c)]
    have ht := by_parts S c (fun j _ => if linked i j then (1 : ℚ) else 0)
    rw [sum_boole] at ht
    exact (sum_congr rfl fun j _ => by
      by_cases hj : linked i j <;> simp [mass, hj]).trans ht.symm
  rw [he]
  exact le_trans (by exact_mod_cast hi.card_le_indepNum) ha.le

private lemma Core.lower (A : Core G S c x) (ha : (G.indepNum : ℚ) < 2/5*N) (i : I) :
    (1/5-x)*N ≤ mass S c i := by
  have a := A.pair ha (i+2)
  have b := A.pair ha (i-2)
  have eqs : ∀ i : I, i+2-1 = i+1 ∧ i+2+1 = i-2 ∧ i-2-1 = i+2 ∧ i-2+1 = i-1 := by decide
  obtain ⟨e,f,g,h⟩ := eqs i
  rw [e,f] at a
  rw [g,h] at b
  linarith only [a,b,five (mass S c) i,total S c,split_size S,A.small,
    Nat.cast_nonneg (α := ℚ) (Fintype.card V)]

private def gap (G : SimpleGraph V) (S : Finset V) (c : V → I) (v : V) (j : I) :=
  mass S c j - deg G (part S c j) v

private def missing (G : SimpleGraph V) (S : Finset V) (c : V → I) (v : V) :=
  gap G S c v (c v-1) + gap G S c v (c v+1)

omit [Fintype V] in
private lemma gap_le (v : V) {j : I} (hj : linked (c v) j) :
    gap G S c v j ≤ missing G S c v := by
  have h (i : I) : 0 ≤ gap G S c v i := sub_nonneg.mpr (deg_bound G _ _)
  rcases hj with rfl|rfl
  · exact le_add_of_nonneg_right (h _)
  exact le_add_of_nonneg_left (h _)

private lemma Core.zero (A : Core G S c x) {v : V} (hv : v ∈ S) {j : I}
    (hj : ¬linked (c v) j) : deg G (part S c j) v = 0 := by
  refine sum_eq_zero fun u hu => ite_eq_right fun e => hj ?_
  obtain ⟨hu',rfl⟩ := mem_filter.mp hu
  exact A.hom v hv u hu' e

private lemma Core.loss_bound (A : Core G S c x) (ha : (G.indepNum : ℚ) < 2/5*N)
    {v : V} (hv : v ∈ S) : missing G S c v ≤ loss G v + #Sᶜ := by
  have eq : deg G S v = deg G (part S c (c v-1)) v + deg G (part S c (c v+1)) v := by
    rw [← sum_linked (c v) (fun j => deg G (part S c j) v)]
    unfold deg
    rw [← sum_fiberwise S c (arc G v)]
    refine sum_congr rfl fun j _ => ?_
    split
    · rfl
    · exact A.zero hv (by assumption)
  unfold missing gap loss
  linarith only [eq, A.pair ha (c v), restrict_deg G S v]

/-- A forbidden edge forces the two endpoint deficits together to
cover an entire common neighbor class. -/
private lemma Core.shared (A : Core G S c x) (ht : G.CliqueFree 3)
    (ha : (G.indepNum : ℚ) < 2/5*N) {v w : V} (e : G.Adj v w)
    (h : ¬linked (c v) (c w)) : (1/5-x)*N ≤ missing G S c v + missing G S c w := by
  obtain ⟨j,hv,hw⟩ := common _ _ h
  have h₁ := gap_le (G := G) (S := S) v hv
  have h₂ := gap_le (G := G) (S := S) w hw
  have h₃ := A.lower ha j
  unfold gap mass at h₁ h₂ h₃
  linarith only [h₁, h₂, h₃, disjoint_degrees G ht (part S c j) e]

/-- A neighbor in part j must miss every contact in the adjacent part i. -/
private lemma Core.contact (A : Core G S c x) (ht : G.CliqueFree 3)
    (ha : (G.indepNum : ℚ) < 2/5*N) {v u : V} {i j : I} (hij : linked i j)
    (hu : u ∈ near G (part S c j) v) :
    deg G (part S c i) v ≤ loss G u + x*N := by
  obtain ⟨hu',e⟩ := mem_filter.mp hu
  obtain ⟨hu'',rfl⟩ := mem_filter.mp hu'
  have h := (gap_le (G := G) (S := S) u (flip _ _ hij)).trans (A.loss_bound ha hu'')
  unfold gap mass at h
  linarith only [disjoint_degrees G ht (part S c i) e, h, A.small]

private def Assigned (G : SimpleGraph V) (S : Finset V) (c : V → I) (b : ℚ) :=
  ∀ v j, b*N < deg G (part S c j) v → linked (c v) j

private lemma Core.assign (A : Core G S c x) (b : ℚ) (hb : 0 ≤ b)
    (hind : ∀ v i j, b*N < deg G (part S c i) v →
      b*N < deg G (part S c j) v → ¬linked i j) :
    ∃ d, Core G S d x ∧ Assigned G S d b := by
  have ex (v : V) : ∃ i, (v ∈ S → i = c v) ∧
      ∀ j, b*N < deg G (part S c j) v → linked i j := by
    by_cases hv : v ∈ S
    · refine ⟨c v,fun _ => rfl,fun j hj => ?_⟩
      by_contra h
      rw [A.zero hv h] at hj
      exact (not_lt_of_ge (by positivity)) hj
    obtain ⟨i,hi⟩ := cover (fun j => b*N < deg G (part S c j) v) (hind v)
    exact ⟨i,fun e => (hv e).elim,hi⟩
  choose d hd hd' using ex
  have eq (i) : part S d i = part S c i := filter_congr fun v hv => by rw [hd v hv]
  refine ⟨d, ⟨A.small, A.dense, ?_⟩, ?_⟩
  · intro v hv w hw e
    rw [hd v hv, hd w hw]
    exact A.hom v hv w hw e
  intro v j h
  rw [eq] at h
  exact hd' v j h

private lemma other_three : ∀ i : I, ¬linked i i ∧ ¬linked i (i-2) ∧ ¬linked i (i+2) ∧
    linked (i-1) i ∧ linked (i-1) (i-2) ∧ linked (i+1) i ∧ linked (i+1) (i+2) := by
  decide

/-! ### Enlarge the core to all vertices of degree at least 9n/25 -/

private lemma Core.blocks (A : Core G S c (7/400)) (ht : G.CliqueFree 3)
    (ha : (G.indepNum : ℚ) < 2/5*N) (v : V) (i j : I) (hij : linked i j)
    (hi : 23/400*N < deg G (part S c i) v) : deg G (part S c j) v = 0 := by
  refine sum_eq_zero fun u hu => ite_eq_right fun e => ?_
  have h := A.contact ht ha (v := v) (u := u) hij (mem_filter.mpr ⟨hu,e⟩)
  unfold loss at h
  linarith only [hi,h,A.dense u (mem_filter.mp hu).1]

/-- Each high vertex has two large contacts. With one large contact,
two classes contribute zero, and the other three together fall short. -/
private lemma Core.recover (A : Core G S c (7/400)) (ht : G.CliqueFree 3)
    (ha : (G.indepNum : ℚ) < 2/5*N) (hc : Assigned G S c (23/400)) (v : V)
    (hv : 9/25*N ≤ deg G univ v) : missing G S c v ≤ 23/400*N := by
  let i := c v
  let d (j : I) := deg G (part S c j) v
  have sum : ∑ j, d j = deg G S v := sum_fiberwise S c (arc G v)
  have hd : 9/25*N ≤ d i + d (i+1) + d (i+2) + d (i-2) + d (i-1) + 7/400*N := by
    rw [← five d, sum]
    exact hv.trans ((restrict_deg G S v).trans (add_le_add le_rfl A.small))
  have small (j : I) (hj : ¬linked i j) : d j ≤ 23/400*N :=
    le_of_not_gt fun h => hj (hc v j h)
  obtain ⟨h₀,h₁,h₂,a,b,e,f⟩ := other_three i
  have d₀ := small _ h₀
  have d₁ := small _ h₁
  have d₂ := small _ h₂
  have cap : mass S c (i-1) + mass S c (i+1) ≤ 2/5*N := A.pair ha i
  have up (j : I) : d j ≤ mass S c j := deg_bound G _ _
  have nn : 0 < N := by linarith [Nat.cast_nonneg (α := ℚ) G.indepNum]
  change (mass S c (i-1) - d (i-1)) + (mass S c (i+1) - d (i+1)) ≤ _
  by_cases l : 23/400*N < d (i-1)
  · have u : d i = 0 := A.blocks ht ha v _ _ a l
    have w : d (i-2) = 0 := A.blocks ht ha v _ _ b l
    by_cases r : 23/400*N < d (i+1)
    · have z : d (i+2) = 0 := A.blocks ht ha v _ _ f r
      linarith only [cap,hd,u,w,z]
    linarith only [hd,u,w,d₂,r,up (i-1),cap,A.lower ha (i+1),nn]
  by_cases r : 23/400*N < d (i+1)
  · have u : d i = 0 := A.blocks ht ha v _ _ e r
    have w : d (i+2) = 0 := A.blocks ht ha v _ _ f r
    linarith only [hd,u,w,d₁,l,up (i+1),cap,A.lower ha (i-1),nn]
  linarith only [hd,d₀,d₁,d₂,l,r,nn]

private lemma largeCore (ht : G.CliqueFree 3) (ha : (G.indepNum : ℚ) < 2/5*N)
    (he : 1999*N^2 ≤ 10000*(G.edgeSet.ncard : ℚ)) :
    ∃ S c, Core G S c (1/200) := by
  obtain ⟨S,c,A⟩ := getCore G ht ha he
  have hind (v : V) (i j : I) (hi : 23/400*N < deg G (part S c i) v)
      (hj : 23/400*N < deg G (part S c j) v) (e : linked i j) : False := by
    rw [A.blocks ht ha v i j e hi] at hj
    exact (not_lt_of_ge (by positivity)) hj
  obtain ⟨d,B,hc⟩ := A.assign (23/400) (by norm_num) hind
  refine ⟨high G (9/25),d,⟨?_,fun _ hv => (mem_filter.mp hv).2,?_⟩⟩
  · linarith only [discarded G ht ha he (9/25)]
  intro v hv w hw e
  by_contra h
  have hn : 0 < N := by linarith [Nat.cast_nonneg (α := ℚ) G.indepNum]
  linarith only [B.shared ht ha e h, B.recover ht ha hc v (mem_filter.mp hv).2,
    B.recover ht ha hc w (mem_filter.mp hw).2, hn]

/-! ### Assign the remaining vertices using the global loss bound -/

/-- Two adjacent contacts of size above 13n/1000 would already cost
more than the whole loss budget. Their vertex sets are disjoint. -/
private lemma Core.separate (A : Core G S c (1/200)) (ht : G.CliqueFree 3)
    (ha : (G.indepNum : ℚ) < 2/5*N) (he : 1999*N^2 ≤ 10000*(G.edgeSet.ncard : ℚ))
    (v : V) (i j : I) (hi : 13/1000*N < deg G (part S c i) v)
    (hj : 13/1000*N < deg G (part S c j) v) (hij : linked i j) : False := by
  let R (k : I) := near G (part S c k) v
  have hd : Disjoint (R i) (R j) := by
    refine disjoint_left.mpr fun u hu hu' => ?_
    have a : c u = i := (mem_filter.mp (mem_filter.mp hu).1).2
    have b : c u = j := (mem_filter.mp (mem_filter.mp hu').1).2
    exact (show ∀ i : I, ¬linked i i by decide) i ((a.symm.trans b).symm ▸ hij)
  have h (u : V) (hu : u ∈ R i ∪ R j) : 1/125*N ≤ loss G u := by
    rcases mem_union.mp hu with h|h
    · linarith only [hj,A.contact ht ha (flip _ _ hij) h]
    linarith only [hi,A.contact ht ha hij h]
  have hl := limited G ht ha he _ _ h
  rw [card_union_of_disjoint hd, Nat.cast_add] at hl
  rw [deg_card] at hi hj
  linarith only [hi,hj,hl,Nat.cast_nonneg (α := ℚ) (Fintype.card V)]

/-- A contact over 3n/50 forces each adjacent contact down to n/275. -/
private lemma Core.suppress (A : Core G S c (1/200)) (ht : G.CliqueFree 3)
    (ha : (G.indepNum : ℚ) < 2/5*N) (he : 1999*N^2 ≤ 10000*(G.edgeSet.ncard : ℚ))
    (v : V) (i j : I) (hij : linked i j) (hi : 3/50*N < deg G (part S c i) v) :
    deg G (part S c j) v ≤ N/275 := by
  have h (u : V) (hu : u ∈ near G (part S c j) v) : 11/200*N ≤ loss G u := by
    linarith only [hi, A.contact ht ha hij hu]
  rw [deg_card]
  linarith only [limited G ht ha he _ _ h]

/-! ### Paying for deviations from the complete pentagon

The estimates below use sums over five halves (one orientation). The other
orientation has the same estimates and is unnecessary. A bad edge costs at
most 12/5 and a missing template edge saves at least 9/20 in these units. -/

private def pays (G : SimpleGraph V) (S : Finset V) (c : V → I) (v : V) :=
  19/200*N ≤ missing G S c v

private lemma Core.not_pays (A : Core G S c (1/200)) (ha : (G.indepNum : ℚ) < 2/5*N)
    {v : V} (hv : v ∈ S) : ¬pays G S c v := by
  unfold pays
  have h := A.loss_bound ha hv
  unfold loss at h
  linarith only [ha, h, A.dense v hv, A.small, Nat.cast_nonneg (α := ℚ) G.indepNum]

/-- Two nonpaying endpoints of a forbidden edge would share a neighbor
in a common allowed part, even when their labels agree. -/
private lemma Core.bad (A : Core G S c (1/200)) (ht : G.CliqueFree 3)
    (ha : (G.indepNum : ℚ) < 2/5*N) {v w : V} (e : G.Adj v w)
    (h : ¬linked (c v) (c w)) : pays G S c v ∨ pays G S c w := by
  unfold pays
  by_contra! hn
  linarith only [hn.1, hn.2, A.shared ht ha e h,
    Nat.cast_nonneg (α := ℚ) (Fintype.card V)]

/-- Each contact over 3n/50 restricts two forbidden classes to n/275.
Each smaller allowed contact supplies at least 27n/200 missing edges.
Reserve the full exceptional set as possible additional bad neighbors. -/
private lemma Core.budget (A : Core G S c (1/200)) (ht : G.CliqueFree 3)
    (ha : (G.indepNum : ℚ) < 2/5*N) (he : 1999*N^2 ≤ 10000*(G.edgeSet.ncard : ℚ))
    (hc : Assigned G S c (13/1000))
    (v : V) (hp : pays G S c v) :
    12/5*(deg G (part S c (c v)) v + deg G (part S c (c v-2)) v +
      deg G (part S c (c v+2)) v + #Sᶜ) ≤ 9/20*missing G S c v := by
  let i := c v
  let d (j : I) := deg G (part S c j) v
  have small (j : I) (hj : ¬linked i j) : d j ≤ 13/1000*N :=
    le_of_not_gt fun h => hj (hc v j h)
  obtain ⟨h₀,h₁,h₂,a,b,e,f⟩ := other_three i
  have d₀ := small i h₀
  have d₁ := small _ h₁
  have d₂ := small _ h₂
  change 12/5*(d i + d (i-2) + d (i+2) + #Sᶜ) ≤ 9/20*missing G S c v
  have miss : missing G S c v = (mass S c (i-1) - d (i-1)) +
      (mass S c (i+1) - d (i+1)) := rfl
  have lo := A.lower ha (i-1)
  have hi := A.lower ha (i+1)
  have nn := Nat.cast_nonneg (α := ℚ) (Fintype.card V)
  have nonneg (j : I) : d j ≤ mass S c j := deg_bound G _ _
  unfold pays at hp
  by_cases l : 3/50*N < d (i-1)
  · have x : d i ≤ N/275 := A.suppress ht ha he v _ _ a l
    have y : d (i-2) ≤ N/275 := A.suppress ht ha he v _ _ b l
    by_cases r : 3/50*N < d (i+1)
    · have z : d (i+2) ≤ N/275 := A.suppress ht ha he v _ _ f r
      linarith only [x,y,z,A.small,hp,nn]
    linarith only [x,y,d₂,A.small,miss,hi,r,nonneg (i-1),nn]
  by_cases r : 3/50*N < d (i+1)
  · have x : d i ≤ N/275 := A.suppress ht ha he v _ _ e r
    have y : d (i+2) ≤ N/275 := A.suppress ht ha he v _ _ f r
    linarith only [x,y,d₁,A.small,miss,lo,l,nonneg (i+1),nn]
  linarith only [d₀,d₁,d₂,A.small,miss,lo,hi,l,r,nn]

/-- A directed charge from v to w. Only edges into the core give credit. -/
private def charge (G : SimpleGraph V) (S : Finset V) (c : V → I) (v w : V) : ℚ :=
  if pays G S c v then
    if linked (c v) (c w) then
      if w ∈ S then -(9/20)*(1 - arc G v w) else 0
    else 12/5*arc G v w
  else 0

private lemma Core.row (A : Core G S c (1/200)) (ht : G.CliqueFree 3)
    (ha : (G.indepNum : ℚ) < 2/5*N) (he : 1999*N^2 ≤ 10000*(G.edgeSet.ncard : ℚ))
    (hc : Assigned G S c (13/1000)) (v : V) :
    ∑ w, charge G S c v w ≤ 0 := by
  by_cases hp : pays G S c v
  case neg => simp [charge, hp]
  let i := c v
  let d (j : I) := deg G (part S c j) v
  let F (j : I) := if linked i j then -(9/20)*gap G S c v j else 12/5*d j
  have eq : ∑ w ∈ S, charge G S c v w = ∑ j, F j := by
    rw [← sum_fiberwise S c (charge G S c v)]
    refine sum_congr rfl fun j _ => ?_
    change ∑ w ∈ part S c j, charge G S c v w = F j
    have hj (w) (hw : w ∈ part S c j) : charge G S c v w =
        if linked i j then -(9/20)*(1 - arc G v w) else 12/5*arc G v w := by
      obtain ⟨hw',hwj⟩ := mem_filter.mp hw
      simp [charge,hp,hw',hwj,i]
    rw [sum_congr rfl hj]
    by_cases h : linked i j <;>
      simp [F,h,d,gap,mass,deg,← mul_sum,sum_sub_distrib]
  have hu : ∑ w ∈ Sᶜ, charge G S c v w ≤ (#Sᶜ : ℚ)*(12/5) := by
    have bound (w : V) (hw : w ∈ Sᶜ) : charge G S c v w ≤ 12/5 := by
      simp only [charge, hp, mem_compl.mp hw, ↓reduceIte, arc]
      split_ifs <;> norm_num
    simpa using sum_le_sum bound
  rw [← sum_add_sum_compl S, eq, five F i]
  obtain ⟨a,b,e,_⟩ := other_three i
  have left : linked i (i-1) := .inl rfl
  have right : linked i (i+1) := .inr rfl
  simp only [F,a,b,e,left,right,↓reduceIte]
  have hb := A.budget ht ha he hc v hp
  unfold missing at hb
  unfold d i
  linarith only [hb, hu]

/-! ### Five fractional halves

Take k and k+2 in full and a fraction of k-1. Reversing the cycle gives
the other five choices of §6.3. The sum of costs, and both coefficient
bounds, already hold for this orientation alone. -/

private def wt (t : I → ℚ) (k i : I) : ℚ :=
  (if i = k then 1 else 0) + (if i = k+2 then 1 else 0) +
  (if i = k-1 then t k else 0)

private lemma wt_values (t : I → ℚ) (k : I) :
    wt t k k = 1 ∧ wt t k (k+1) = 0 ∧ wt t k (k+2) = 1 ∧
    wt t k (k-2) = 0 ∧ wt t k (k-1) = t k := by
  have h : ∀ k : I, k ≠ k+2 ∧ k ≠ k-1 ∧ k+1 ≠ k ∧ k+1 ≠ k+2 ∧ k+1 ≠ k-1 ∧
      k+2 ≠ k-1 ∧ k-2 ≠ k ∧ k-2 ≠ k+2 ∧ k-2 ≠ k-1 := by decide
  obtain ⟨a,b,c,d,e,f,g,h',j⟩ := h k
  simp [wt,a,b,c,d,e,f,g,h',j,a.symm,b.symm,f.symm]

private def Valid (t : I → ℚ) := ∀ k, 9/20 ≤ t k ∧ t k ≤ 3/5

private lemma box {t : I → ℚ} (ht : Valid t) (k i : I) :
    0 ≤ wt t k i ∧ wt t k i ≤ 1 := by
  obtain ⟨a,b,c,d,e⟩ := wt_values t k
  have h : ∀ k i : I, i = k ∨ i = k+1 ∨ i = k+2 ∨ i = k-2 ∨ i = k-1 := by decide
  rcases h k i with rfl|rfl|rfl|rfl|rfl <;> simp [a,b,c,d,e]
  constructor <;> linarith [(ht k).1,(ht k).2]

private lemma wt_sum (t : I → ℚ) (k : I) (f : I → ℚ) :
    ∑ i, wt t k i * f i = f k + f (k+2) + t k * f (k-1) := by
  simp [wt,add_mul,ite_mul,sum_add_distrib]

private lemma coeff_min {t : I → ℚ} (ht : Valid t) {i j : I} (h : linked i j) :
    9/20 ≤ ∑ k, wt t k i * wt t k j := by
  have h' (k : I) : wt t k i * wt t k j ≤ ∑ a, wt t a i * wt t a j :=
    single_le_sum (fun a _ => mul_nonneg (box ht a i).1 (box ht a j).1) (mem_univ k)
  rcases h with rfl|rfl
  · apply le_trans _ (h' i)
    rw [(wt_values t i).1, (wt_values t i).2.2.2.2, one_mul]
    exact (ht i).1
  apply le_trans _ (h' (i+1))
  have eq : wt t (i+1) i = t (i+1) := by simpa using (wt_values t (i+1)).2.2.2.2
  rw [eq, (wt_values t (i+1)).1, mul_one]
  exact (ht _).1

/-- Each column has two ones and just one fractional entry. -/
private lemma column_sq {t : I → ℚ} (ht : Valid t) (i : I) :
    ∑ k, (wt t k i)^2 ≤ 12/5 := by
  have eq (f : I → ℚ) : ∑ k, wt t k i * f k =
      f i + f (i-2) + t (i+1) * f (i+1) := by
    simp only [wt, show ∀ k : I, i = k+2 ↔ k = i-2 from
      (show ∀ i k : I, i = k+2 ↔ k = i-2 by decide) i,
      show ∀ k : I, i = k-1 ↔ k = i+1 from
      (show ∀ i k : I, i = k-1 ↔ k = i+1 by decide) i,
      add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq, sum_ite_eq',
      mem_univ, ↓reduceIte]
  have a : wt t (i-2) i = 1 := by simpa using (wt_values t (i-2)).2.2.1
  have b : wt t (i+1) i = t (i+1) := by simpa using (wt_values t (i+1)).2.2.2.2
  simp only [sq]
  rw [eq (fun k => wt t k i), (wt_values t i).1, a, b]
  have u := (ht (i+1)).2
  linarith only [mul_self_le_mul_self (by linarith [(ht (i+1)).1]) u]

private lemma coeff_max {t : I → ℚ} (ht : Valid t) (i j : I) :
    ∑ k, wt t k i * wt t k j ≤ 12/5 := by
  have h (k : I) : 2*(wt t k i * wt t k j) ≤ (wt t k i)^2 + (wt t k j)^2 := by
    linarith only [sq_nonneg (wt t k i - wt t k j)]
  have hu := sum_le_sum (s := univ) fun k _ => h k
  rw [← mul_sum, sum_add_distrib] at hu
  linarith only [hu, column_sq ht i, column_sq ht j]

private lemma color_sum (c : V → I) (f : I → ℚ) :
    ∑ v, f (c v) = ∑ i, f i * mass univ c i := by
  rw [by_parts univ c (fun i _ => f i)]
  simp [mass,mul_comm]

private lemma split_mass (S : Finset V) (c : V → I) (i : I) :
    mass univ c i = mass S c i + mass Sᶜ c i := by
  simpa only [mass, part, sum_boole] using
    (sum_add_sum_compl S (fun v => if c v = i then (1 : ℚ) else 0)).symm

private lemma Core.sizes (A : Core G S c (1/200)) (ha : (G.indepNum : ℚ) < 2/5*N) (i : I) :
    39/200*N ≤ mass univ c i ∧ mass univ c i ≤ 21/100*N ∧
    mass univ c i + mass univ c (i+2) ≤ 81/200*N := by
  have h : mass S c i + mass S c (i+2) ≤ 2/5*N := by
    have h' := A.pair ha (i+1)
    rwa [add_sub_cancel_right, (show ∀ i : I, i+1+1 = i+2 by decide) i] at h'
  have he : mass Sᶜ c i + mass Sᶜ c (i+2) ≤ #Sᶜ := by
    have nn (j : I) : 0 ≤ mass Sᶜ c j := Nat.cast_nonneg _
    linarith only [total Sᶜ c, five (mass Sᶜ c) i, nn (i+1), nn (i-2), nn (i-1)]
  rw [split_mass S c i, split_mass S c (i+2)]
  have nn (j : I) : 0 ≤ mass Sᶜ c j := Nat.cast_nonneg _
  refine ⟨by linarith [A.lower ha i, nn i], ?_, ?_⟩ <;>
    linarith only [h, A.lower ha (i+2), he, nn (i+2), A.small,
      Nat.cast_nonneg (α := ℚ) (Fintype.card V)]

private def fillRatio (n : ℚ) (p : I → ℚ) (k : I) :=
  (n/2 - p k - p (k+2)) / p (k-1)

private lemma Core.ratios (A : Core G S c (1/200)) (ha : (G.indepNum : ℚ) < 2/5*N) :
    Valid (fillRatio N (mass univ c)) ∧
    ∀ k, fillRatio N (mass univ c) k * mass univ c (k-1) =
      N/2 - mass univ c k - mass univ c (k+2) := by
  have hn : 0 < N := by linarith [Nat.cast_nonneg (α := ℚ) G.indepNum]
  have hp (i : I) : 0 < mass univ c i := by linarith [(A.sizes ha i).1]
  constructor
  · intro k
    unfold fillRatio
    rw [le_div_iff₀ (hp _), div_le_iff₀ (hp _)]
    obtain ⟨a,_,b⟩ := A.sizes ha k
    obtain ⟨d,e,_⟩ := A.sizes ha (k-1)
    constructor <;> linarith [(A.sizes ha (k+2)).1]
  exact fun k => div_mul_cancel₀ _ (hp _).ne'

/-- Ordered cost in the complete template, on the original vertex type. -/
private def model (t : I → ℚ) (c : V → I) (k : I) :=
  ∑ v, ∑ w, if linked (c v) (c w) then wt t k (c v) * wt t k (c w) else 0

private lemma model_eq (t : I → ℚ) (c : V → I) (k : I) :
    model t c k = 2 * mass univ c k * (t k * mass univ c (k-1)) := by
  let p := mass univ c
  let r (i : I) := wt t k (i-1)*p (i-1) + wt t k (i+1)*p (i+1)
  have hr (i : I) :
      (∑ w, if linked i (c w) then wt t k i * wt t k (c w) else 0) = wt t k i * r i := by
    rw [color_sum c (fun j => if linked i j then wt t k i * wt t k j else 0)]
    simp only [ite_mul, zero_mul, sum_linked, r, p]
    ring
  have eq : model t c k = ∑ i, wt t k i * (r i * p i) := by
    unfold model
    simp_rw [hr]
    rw [color_sum c (fun i => wt t k i * r i)]
    simp [p,mul_assoc]
  rw [eq, wt_sum t k (fun i => r i * p i)]
  obtain ⟨a,b,_,e,f⟩ := wt_values t k
  have h : ∀ k : I, k+2-1 = k+1 ∧ k+2+1 = k-2 ∧ k-1-1 = k-2 ∧ k-1+1 = k := by decide
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h k
  simp only [r,p,h₁,h₂,h₃,h₄,a,b,e,f]
  ring

/-- The slack in the sum of the five ordered costs is exactly the
sum of the squared imbalances of the five nonadjacent pairs. -/
private lemma balance (p : I → ℚ) (n : ℚ) (h : ∑ i, p i = n) :
    (∑ i, 2*p i*(n/2 - p i - p (i+2))) +
    (∑ i, (p i + p (i+2) - 2/5*n)^2) = n^2/5 := by
  have shift (f : I → ℚ) : ∑ i, f (i+2) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight (2 : I)) f
  have eq (i : I) : 2*p i*(n/2 - p i - p (i+2)) + (p i + p (i+2) - 2/5*n)^2 =
      n*p i - (4/5*n)*(p i + p (i+2)) + (2/5*n)^2 - p i^2 + p (i+2)^2 := by ring
  rw [← sum_add_distrib, sum_congr rfl (fun i _ => eq i)]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, shift p, shift (fun i => p i^2),
    h, sum_const, card_univ, show Fintype.card I = 5 by decide, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private lemma Core.halves (A : Core G S c (1/200)) (ha : (G.indepNum : ℚ) < 2/5*N) :
    ∃ t, Valid t ∧ (∀ k, 2*(∑ v, wt t k (c v)) = N) ∧ ∑ k, model t c k ≤ N^2/5 := by
  let p := mass univ c
  let t := fillRatio N p
  obtain ⟨h,hfill⟩ := A.ratios ha
  refine ⟨t, h, fun k => ?_, ?_⟩
  · rw [color_sum c (wt t k), wt_sum]
    unfold t p
    rw [hfill]
    ring
  have hp : ∑ k, p k = N := by rw [total,card_univ]
  have hm (k : I) : model t c k = 2*p k*(N/2 - p k - p (k+2)) := by
    rw [model_eq, hfill]
  rw [sum_congr rfl (fun k _ => hm k), ← balance p N hp]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

/-- Compare one ordered pair in the two costs. A missing edge is
credited at most once since a core vertex never pays. A bad edge
is charged at least once, even if both endpoints are exceptional. -/
private lemma Core.compare (A : Core G S c (1/200)) (ht : G.CliqueFree 3)
    (ha : (G.indepNum : ℚ) < 2/5*N) {t : I → ℚ} (hb : Valid t) (v w : V) :
    (∑ k, wt t k (c v) * (arc G v w * wt t k (c w))) ≤
    (∑ k, if linked (c v) (c w) then wt t k (c v) * wt t k (c w) else 0) +
      charge G S c v w + charge G S c w v := by
  by_cases h : linked (c v) (c w)
  · have h' := flip _ _ h
    by_cases e : G.Adj v w
    · simp [charge,h,h',arc,e,e.symm]
    have e' : ¬G.Adj w v := fun a => e a.symm
    have hm := coeff_min hb h
    by_cases hv : v ∈ S
    · simp only [charge,h,h',arc,e,e',hv,A.not_pays ha hv,↓reduceIte,zero_mul,mul_zero,
        sum_const_zero]
      split_ifs <;> linarith only [hm]
    simp only [charge,h,h',arc,e,hv,↓reduceIte,zero_mul,mul_zero,sum_const_zero]
    split_ifs <;> linarith only [hm]
  have h' : ¬linked (c w) (c v) := fun a => h (flip _ _ a)
  by_cases e : G.Adj v w
  · have hm := coeff_max hb (c v) (c w)
    rcases A.bad ht ha e h with hp|hp <;>
      simp only [charge,h,h',arc,e,e.symm,hp,↓reduceIte,one_mul,mul_one,sum_const_zero] <;>
      split_ifs <;> linarith only [hm]
  have e' : ¬G.Adj w v := fun a => e a.symm
  simp [charge,arc,h,h',e,e']

private lemma reorder (f : I → V → V → ℚ) :
    ∑ v, ∑ w, ∑ k, f k v w = ∑ k, ∑ v, ∑ w, f k v w := by
  simp_rw [show ∀ v, ∑ w, ∑ k, f k v w = ∑ k, ∑ w, f k v w from fun _ => sum_comm]
  rw [sum_comm]

private lemma Core.average (A : Core G S c (1/200)) (ht : G.CliqueFree 3)
    (ha : (G.indepNum : ℚ) < 2/5*N) (he : 1999*N^2 ≤ 10000*(G.edgeSet.ncard : ℚ))
    (hc : Assigned G S c (13/1000)) {t : I → ℚ} (hb : Valid t) :
    ∑ k, pairCost G (fun v => wt t k (c v)) (fun v => wt t k (c v)) ≤ ∑ k, model t c k := by
  have h := sum_le_sum (s := univ) fun v _ =>
    sum_le_sum (s := univ) fun w _ => A.compare ht ha hb v w
  simp only [sum_add_distrib] at h
  rw [reorder (fun k v w => wt t k (c v) * (arc G v w * wt t k (c w))),
    reorder (fun k v w => if linked (c v) (c w) then wt t k (c v) * wt t k (c w) else 0)] at h
  have hu : ∑ v, ∑ w, charge G S c v w ≤ 0 :=
    sum_nonpos fun v _ => A.row ht ha he hc v
  exact h.trans (add_le_of_nonpos_right (by rw [sum_comm]; exact hu) |>.trans
    (add_le_of_nonpos_right hu))

private lemma exact_of_caps (ht : G.CliqueFree 3) (ha : (G.indepNum : ℚ) < 2/5*N)
    (he : 1999*N^2 ≤ 10000*(G.edgeSet.ncard : ℚ)) : Good G 1 50 := by
  obtain ⟨S,c,A⟩ := largeCore ht ha he
  obtain ⟨d,B,hc⟩ := A.assign (13/1000) (by norm_num) (A.separate ht ha he)
  obtain ⟨t,hb,hm,hu⟩ := B.halves ha
  let x (k : I) (v : V) := wt t k (d v)
  have hav : ∑ k, pairCost G (x k) (x k) ≤ N^2/5 := (B.average ht ha he hc hb).trans hu
  by_contra h
  have hl (k : I) : N^2/25 < pairCost G (x k) (x k) := by
    by_contra! hk
    apply h
    apply good_of_fractional G 1 50 (x k) (fun v => box hb k (d v)) (hm k).ge
    unfold cost
    push_cast
    linarith only [hk]
  have hs := sum_lt_sum_of_nonempty (s := univ) (univ_nonempty : (univ : Finset I).Nonempty)
    (fun k _ => hl k)
  rw [sum_const, card_univ, show Fintype.card I = 5 by decide, nsmul_eq_mul, Nat.cast_ofNat] at hs
  linarith only [hs,hav]

end Pentagon

/-- The upper regime starts strictly below 1/5. -/
theorem high_density_exact_50 (V : Type) [Fintype V] (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (he : 10000 * G.edgeSet.ncard ≥ 1999 * Fintype.card V ^ 2) :
    Good G 1 50 := by
  by_cases h : 2/5 * (Fintype.card V : ℚ) ≤ G.indepNum
  · exact good_of_indepNum G ht 1 50 (2/5) h (by norm_num [expansionBound, max_def])
  exact Pentagon.exact_of_caps ht (lt_of_not_ge h) (by exact_mod_cast he)

theorem high_density_exact_50_raw (V : Type) [Fintype V] (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (he : 10000 * G.edgeSet.ncard ≥ 1999 * Fintype.card V ^ 2) :
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  simpa only [one_mul] using (high_density_exact_50 V G ht he).witness

/-- Both endpoints included, for every finite order. -/
theorem exact_density_regimes (V : Type) [Fintype V] (G : SimpleGraph V)
    (ht : G.CliqueFree 3)
    (he : 250 * G.edgeSet.ncard ≤ 23 * Fintype.card V ^ 2 ∨
      10000 * G.edgeSet.ncard ≥ 1999 * Fintype.card V ^ 2) : Good G 1 50 :=
  he.elim (low_density_23_250 G ht) (high_density_exact_50 V G ht)

end Erdos128
