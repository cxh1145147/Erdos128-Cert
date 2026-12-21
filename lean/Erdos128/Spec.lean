import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic

/-!
# Erdős Problem 128 — Frozen TCB Specification

This file is the **Trusted Computing Base (TCB)** for `Erdos128-Cert`.
All statements are aligned strictly with `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/128.lean`).

Do NOT weaken hypotheses or modify definitions in this file without explicit
reviewer (Gemini) and user approval.
-/

open SimpleGraph

namespace Erdos128

/--
The official statement of Erdős Problem 128 (matching
`FormalConjectures/ErdosProblems/128.lean`):
if `G` is a graph on `n` vertices such that every induced subgraph on at least
`⌊n / 2⌋` vertices (`2 * V'.ncard + 1 ≥ Fintype.card V`) has strictly more than
`n ^ 2 / 50` edges, then `G` must contain a triangle (`¬ G.CliqueFree 3`).
-/
def Erdos128Conjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3

/--
General rational-constant version of Erdős Problem 128:
if every induced subgraph on at least `⌊n / 2⌋` vertices has strictly more than
`(num / den) * n ^ 2` edges (`den * e(G[V']) > num * n ^ 2`), then `G` contains a triangle.
Setting `num = 1, den = 50` recovers `Erdos128Conjecture` (up to `1 * n^2 = n^2`);
setting `num = 1, den = 39` recovers `erdos_128.variants.constant_39`.
-/
def Erdos128RationalBound (num den : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      den * (G.induce V').edgeSet.ncard > num * Fintype.card V ^ 2) → ¬ G.CliqueFree 3

/--
Fixed-order instance of Erdős Problem 128 on `Fin n`:
every triangle-free graph on `n` vertices has an induced subgraph on at least
`⌊n / 2⌋` vertices with at most `n ^ 2 / 50` edges.
-/
def Erdos128At (n : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin n)),
    (∀ V' : Set (Fin n), 2 * V'.ncard + 1 ≥ n →
      50 * (G.induce V').edgeSet.ncard > n ^ 2) → ¬ G.CliqueFree 3

/--
Balanced blow-up of the 5-cycle `C_5` with parts of size `k` (total `5 * k` vertices),
witnessing asymptotic tightness of the `1/50` constant (and exact tightness when `2 ∣ k`).
-/
def blowupC5 (k : ℕ) : SimpleGraph (ZMod 5 × Fin k) :=
  SimpleGraph.fromRel fun (i, _) (j, _) => i + 1 = j ∨ j + 1 = i

/--
Contrapositive sparse-half formulation for rational threshold `num / den`:
every triangle-free finite graph `G` has a vertex subset `V'` of size at least
`⌊n / 2⌋` spanning at most `(num / den) * n ^ 2` edges.
-/
def SparseHalfBound (num den : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      den * (G.induce V').edgeSet.ncard ≤ num * Fintype.card V ^ 2

end Erdos128
