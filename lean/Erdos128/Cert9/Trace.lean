import Erdos128.Cert9.Tiles
import Erdos128.Cert9.Gather

namespace Erdos128.Cert9
open Cert Finset
set_option maxHeartbeats 2000000
variable {r k : Nat}

def scan9 (f : Nat → Int) (V : Stream9) : Int :=
  ∑ j ∈ range V.size, (get 24 V.counts j : Int) * f (get 24 V.words j)

/-- Every event contributes exactly one unit to its verified slot.
The bound on the total number of events excludes carries, including
into the error digit. The equality holds for every integer evaluator. -/
theorem counted9 {α : Type} [Fintype α] (V : Stream9) (loc : α → Nat) (f : Nat → Int)
    (hcard : Fintype.card α < 16777216)
    (hsize : V.counts < 1 <<< (24 * V.size))
    (heq : ∑ a, 1 <<< (24 * loc a) = V.counts) (g : α → Int)
    (hit : ∀ a, loc a < V.size → f (get 24 V.words (loc a)) = g a) :
    scan9 f V = ∑ a, g a := by
  have hl (a) : loc a < V.size := by
    by_contra! h
    have H : 1 <<< (24*loc a) ≤ V.counts :=
      heq ▸ single_le_sum (f := fun b => 1 <<< (24*loc b)) (fun _ _ => Nat.zero_le _) (mem_univ a)
    simp only [Nat.shiftLeft_eq,one_mul] at H hsize
    exact (not_le.mpr (H.trans_lt hsize)) (Nat.pow_le_pow_right (by decide) (by omega))
  have digit (j) : get 24 V.counts j = ∑ a, if loc a = j then 1 else 0 := by
    rw [← heq,digit_sum]
    · simp only [digit_unit 24 _ _ (by decide)]
    intro b _
    simp only [digit_unit 24 _ _ (by decide)]
    apply lt_of_le_of_lt (b := ∑ _a : α, (1:Nat))
    · exact sum_le_sum fun a _ => by split <;> decide
    simpa using hcard
  unfold scan9
  simp only [digit,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp [hl a,hit a (hl a)]

/-- Evaluating the verified histogram at the constant one counts tiles,
independently of the dictionary, witnesses and host. -/
theorem verifiedMass {t : Tiles9 r k} {P : Roots r} {s : Shape} {A : Lanes}
    {D : Dict} {g w u : Nat} {v : Stream9} (hc : t.size < 16777216)
    (hv : verify9 t P s A D g w u v = true) :
    total v.size (fun j => get 24 v.counts j) = t.size := by
  simp only [verify9,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,total_eq] at hv
  have H := counted9 v (fun j : Fin t.size => locate t P s A D g w u v j)
    (fun _ => 1) (by simpa using hc) hv.1.2 hv.2 (fun _ => 1) (fun _ _ => rfl)
  rw [total_eq, Fin.sum_univ_eq_sum_range]
  simp [scan9] at H
  exact_mod_cast H

end Erdos128.Cert9
