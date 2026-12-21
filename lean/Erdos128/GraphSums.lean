module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Exact ordered sums on finite graphs. This module has no dependency on
the problem specification. All edge-count identities use Mathlib's edgeSet. -/

@[expose] public section
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace Erdos128

variable {V : Type} [Fintype V] (G : SimpleGraph V)

def arc (i j : V) : ℚ := if G.Adj i j then 1 else 0

omit [Fintype V] in
lemma arc_symm (i j : V) : arc G i j = arc G j i := by
  simp only [arc, G.adj_comm i j]

omit [Fintype V] in
@[simp] lemma arc_self (i : V) : arc G i i = 0 := by simp [arc]
omit [Fintype V] in
lemma arc_nonneg (i j : V) : 0 ≤ arc G i j := by unfold arc; split <;> norm_num

def near (S : Finset V) (v : V) := S.filter (G.Adj v)
def deg (S : Finset V) (v : V) : ℚ := ∑ u ∈ S, arc G v u
def edges (S : Finset V) : ℚ := (∑ v ∈ S, deg G S v) / 2

omit [Fintype V] in
lemma deg_card (S : Finset V) (v : V) : deg G S v = #(near G S v) := by
  simp [deg, arc, near, sum_boole]

omit [Fintype V] in
lemma near_indep (ht : G.CliqueFree 3) (S : Finset V) (v : V) :
    G.IsIndepSet ↑(near G S v) := by
  intro x hx y hy hne
  exact G.isIndepSet_neighborSet_of_triangleFree ht v
    (mem_filter.mp hx).2 (mem_filter.mp hy).2 hne

omit [Fintype V] in
lemma sum_near (S T : Finset V) (f : V → ℚ) :
    ∑ v ∈ S, ∑ w ∈ near G T v, f w = ∑ w ∈ T, f w * deg G S w := by
  simp only [near, sum_filter, deg, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_
  rw [arc_symm]
  simp [arc, mul_ite]

lemma arc_sum : ∑ v, ∑ u, arc G v u = 2 * (G.edgeSet.ncard : ℚ) := by
  have hc : #G.edgeFinset = G.edgeSet.ncard :=
    (Set.toFinset_card _).trans (Set.fintypeCard_eq_ncard _)
  rw [← hc, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul,
    G.two_mul_card_edgeFinset, ← sum_boole, Fintype.sum_prod_type]
  rfl

omit [Fintype V] in
lemma edges_eq (S : Finset V) :
    edges G S = ((G.induce ↑S).edgeSet.ncard : ℚ) := by
  unfold edges deg
  rw [div_eq_iff (by norm_num : (2 : ℚ) ≠ 0), mul_comm, ← arc_sum]
  rw [sum_subtype S (p := fun v => v ∈ (↑S : Set V)) (fun _ => Iff.rfl)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_subtype S (p := fun v => v ∈ (↑S : Set V)) (fun _ => Iff.rfl)]
  rfl

lemma edges_univ : edges G univ = G.edgeSet.ncard := by
  unfold edges deg
  rw [arc_sum]
  ring

omit [Fintype V] in
lemma indep_edges {S : Finset V} (hi : G.IsIndepSet ↑S) : edges G S = 0 := by
  unfold edges deg
  suffices ∑ v ∈ S, ∑ w ∈ S, arc G v w = 0 by rw [this, zero_div]
  refine sum_eq_zero fun v hv => sum_eq_zero fun w hw => ?_
  exact ite_eq_right fun h => hi hv hw h.ne h

end Erdos128
