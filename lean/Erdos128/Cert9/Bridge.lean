import Erdos128.Cert9.Actions
import Erdos128.Cert9.Basis
import Erdos128.Cert9.Marginal
import Erdos128.Cert9.Scan

namespace Erdos128.Cert9
open Cert Finset SimpleGraph

variable {l h r k : Nat}

theorem basisTable {P : Roots 7} {s : Shape} {A : Lanes}
    (key : ∀ j : Fin 128, get 12 s.key j = j.val)
    (ok : Segment (fun i => basisCheck P A i = true) 0 s.count) :
    LaneSpec P s 1 A :=
  fun i => laneCheck_of_basis key (ok i (Nat.zero_le _) i.isLt)

/-- An integer score on representatives stands for an invariant orbit sum
whose total over every graph in the band is nonnegative. -/
def Contributes (l h : Nat) (score : Nat → Int) : Prop :=
  ∃ F : Board (Fin 9) → ℚ, Invariant F ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V), Band G 1 43 l h →
      0 ≤ ∑ f : Fin 9 → V, F (restrict (board G) f)) ∧
    ∀ i, i < 1897 → F (board9 (graphs i)) = (score i : ℚ)

theorem Contributes.add {a b : Nat → Int} (ha : Contributes l h a) (hb : Contributes l h b) :
    Contributes l h (fun i => a i + b i) := by
  obtain ⟨F, hf, pf, ef⟩ := ha
  obtain ⟨G, hg, pg, eg⟩ := hb
  refine ⟨fun E => F E + G E, fun E p => congrArg₂ (· + ·) (hf E p) (hg E p), ?_, ?_⟩
  · intro V _ H band
    rw [sum_add_distrib]
    exact add_nonneg (pf V H band) (pg V H band)
  · intro i hi
    simp only [ef i hi, eg i hi, Int.cast_add]

theorem contribution {P : Roots r} {t : Family r k} {D : Dict} {m : Nat → Nat}
    {z : Tiles9 r k} {A : Lanes} {v : Nat → Stream9}
    (op : P.ok = true)
    (actions : Segment (fun i => checkActions P t.shape i = true) 0 t.shape.count)
    (ht : z.valid = true) (table : LaneSpec P t.shape k A)
    (hr : r ≤ 8) (hk : k ≤ 4) (hc : z.size < 16777216) (hh : 8000 ≤ 43*h)
    (ok : t.Valid l h) (hm : Cache P t D m)
    (verified : Segment (fun i => ∃ w u,
      verify9 z P t.shape A D (graphs i) w u (v i) = true) 0 1897) :
    Contributes l h (fun i => (2 * k.factorial^2 : Nat) * (score9 D m (v i) z.size : Int)) := by
  refine ⟨orbit9 (t.trial l h), orbit9_iso _, fun _ _ G H => family_sum G H ok, ?_⟩
  have ha : acts P t.shape := by
    intro j
    rw [← checkActions_eq _ _ _ hr]
    exact actions j (Nat.zero_le _) j.isLt
  intro i hi
  rw [scan_eq op ha ht table hr hk hc hh ok hm (verified i (Nat.zero_le _) hi)]
  push_cast
  ring

theorem finishChecked9 {C : Four} {m : Nat → Int} {score : Nat → Int} (hc : C.FastValid)
    (even : Segment (Checked8 (fun i a b c d => check8 C 1 43 l h a b c d (m i))) 0 410)
    (odd : Contributes l h score)
    (checked : Segment (fun i => decide (score i + projected m i < 0) = true) 0 1897)
    (V : Type) [Fintype V] (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hlo : l * Fintype.card V ^ 2 ≤ 2000 * G.edgeSet.ncard)
    (hhi : 2000 * G.edgeSet.ncard ≤ h * Fintype.card V ^ 2) :
    Good G 1 43 := by
  obtain ⟨F, hf, pos, eq⟩ := odd
  refine finish9 (m := m) hc.valid ?_ F hf ?_ V G ht hlo hhi (pos V G)
  · intro i ha hi
    obtain ⟨_, _, _, _, a, b, c, d, hn⟩ := even i ha hi
    exact upper8 hc.valid a b c d hn
  · intro i ha hi
    rw [eq i hi, ← Int.cast_add]
    exact_mod_cast of_decide_eq_true (checked i ha hi)

end Erdos128.Cert9
