import Erdos128.Spec
import Erdos128.Basic
import Erdos128.LowDensity
import Erdos128.HighDensityIndep
import Erdos128.HighDensityExact

/-! Reduction to the open density interval and the two strict caps.
`MiddleBound` uses units of 1/1000 of the ordered edge density.
`MiddleBound50Strict` below uses the exact edge-count inequalities. -/

open SimpleGraph
namespace Erdos128

def MiddleBound (p q lo hi : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.CliqueFree 3 →
    lo * Fintype.card V ^ 2 < 2000 * G.edgeSet.ncard →
    2000 * G.edgeSet.ncard < hi * Fintype.card V ^ 2 →
    1000 * G.indepNum < hi * Fintype.card V →
    1000 * G.maxDegree < hi * Fintype.card V →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      q * (G.induce S).edgeSet.ncard ≤ p * Fintype.card V ^ 2

theorem sparseHalfBound_of_middle {p q lo hi : ℕ}
    (low : ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
      2000 * G.edgeSet.ncard ≤ lo * Fintype.card V ^ 2 → Good G p q)
    (high : ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
      2000 * G.edgeSet.ncard ≥ hi * Fintype.card V ^ 2 → Good G p q)
    (caps : ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.CliqueFree 3 → ¬Good G p q →
      1000 * G.indepNum < hi * Fintype.card V ∧ 1000 * G.maxDegree < hi * Fintype.card V)
    (mid : MiddleBound p q lo hi) : SparseHalfBound p q := by
  classical
  intro V _ G ht
  by_cases hg : Good G p q
  · exact hg.witness
  obtain ⟨ha, hd⟩ := caps G ht hg
  exact mid V G ht (lt_of_not_ge fun h => hg (low G ht h))
    (lt_of_not_ge fun h => hg (high G ht h)) ha hd

theorem middle_42 (h : MiddleBound 1 42 228 373) : SparseHalfBound 1 42 :=
  sparseHalfBound_of_middle low_density_42 high_density_42 reduction_42 h

theorem middle_43 (h : MiddleBound 1 43 221 377) : SparseHalfBound 1 43 :=
  sparseHalfBound_of_middle low_density_43 high_density_43 reduction_43 h

theorem middle_5_211 (h : MiddleBound 5 211 221 377) : SparseHalfBound 5 211 :=
  sparseHalfBound_of_middle
    (fun G ht he => (low_density_43 G ht he).mono (by decide) (by decide))
    (fun G ht he => (high_density_43 G ht he).mono (by decide) (by decide))
    (fun G _ ht bad => reduction_43 G ht fun hg => bad (hg.mono (by decide) (by decide))) h

theorem middle_23_1000 (h : MiddleBound 23 1000 218 379) : SparseHalfBound 23 1000 :=
  sparseHalfBound_of_middle low_density_23_1000 high_density_23_1000 reduction_23_1000 h

theorem middle_44 (h : MiddleBound 1 44 215 381) : SparseHalfBound 1 44 :=
  sparseHalfBound_of_middle low_density_44 high_density_44 reduction_44 h

theorem middle_45 (h : MiddleBound 1 45 209 385) : SparseHalfBound 1 45 :=
  sparseHalfBound_of_middle low_density_45 high_density_45 reduction_45 h

theorem middle_50 (h : MiddleBound 1 50 184 400) : SparseHalfBound 1 50 :=
  sparseHalfBound_of_middle low_density_50 high_density_50 reduction_50 h

/-- The improved upper density endpoint needs finer units than `MiddleBound`.
The two caps still come from the independent-set reduction at 2/5. -/
def MiddleBound50Strict : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.CliqueFree 3 →
    23 * Fintype.card V ^ 2 < 250 * G.edgeSet.ncard →
    10000 * G.edgeSet.ncard < 1999 * Fintype.card V ^ 2 →
    1000 * G.indepNum < 400 * Fintype.card V →
    1000 * G.maxDegree < 400 * Fintype.card V →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

theorem middle_50_strict (h : MiddleBound50Strict) : SparseHalfBound 1 50 := by
  classical
  intro V _ G ht
  by_cases hg : Good G 1 50
  · exact hg.witness
  obtain ⟨ha,hd⟩ := reduction_50 G ht hg
  have he := mt (exact_density_regimes V G ht) hg
  push Not at he
  simpa only [one_mul] using h V G ht he.1 he.2 ha hd

end Erdos128
