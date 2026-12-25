import Erdos128.Cert.Finish
import Erdos128.Cert9.Matrix
import Erdos128.Cert9.Replay

namespace Erdos128.Cert9
open Cert Finset
set_option maxHeartbeats 3000000
variable {r k l h : Nat}

/-- A second bias is removed once per tile, after summing the
stabilizer lanes. The check is an equality of unbounded naturals. -/
def baseShift : Nat := 85070591730234615865843651857942052864

def slotSum (t : Family r k) (D : Dict) (c n : Nat) :=
  force (root c) fun i =>
  force (link c) fun e =>
  force (D.vec i (fstKey c)) fun X =>
  force (D.vec i (sndKey c)) fun Y =>
    total n fun j =>
      force (Nat.mul 16 j) fun z =>
        (t.block i).lookup k e
          (Nat.mod (Nat.mod (Nat.shiftRight X z) 65536) t.shape.modulus)
          (Nat.mod (Nat.mod (Nat.shiftRight Y z) 65536) t.shape.modulus)

def slotOK (P : Roots r) (t : Family r k) (D : Dict) (m : Nat → Nat) (a : Nat) :=
  force (D.code a) fun c => force (P.autos (root c)).length fun n =>
    Nat.beq (Nat.add (m a) (Nat.mul n 5192296858534827628530496329220096))
      (Nat.add (slotSum t D c n) baseShift)

def Cache (P : Roots r) (t : Family r k) (D : Dict) (m : Nat → Nat) :=
  0 < D.size ∧ Segment (fun a => slotOK P t D m a = true) 0 D.size

lemma interval {f : Nat → Bool} {a b : Nat}
    (hf : every (b-a) (fun j => f (a+j)) = true) :
    Segment (fun j => f j = true) a b := by
  intro j hj he
  simpa only [Nat.add_sub_of_le hj] using all_at hf ⟨j-a,by omega⟩

lemma checkedSlot {P : Roots r} {t : Family r k} {D : Dict} {m : Nat → Nat}
    (hh : 8000 ≤ 43*h) (ok : t.Valid l h) (hm : Cache P t D m) (a : Nat) :
    (m (a % D.size) : Int) - baseShift =
    entry9 P (t.trial l h) D (D.code (a % D.size)) := by
  let c := D.code (a % D.size)
  let i := root c
  let n := (P.autos i).length
  have H := hm.2 (a % D.size) (Nat.zero_le _) (Nat.mod_lt _ hm.1)
  simp only [slotOK,force_eq,Nat.beq_eq,addN,mulN] at H
  have hslot : (m (a % D.size) : Int) + n * pad = slotSum t D c n + (baseShift:Int) := by
    change m (a % D.size) + n * 5192296858534827628530496329220096 = slotSum t D c n + baseShift at H
    change (m (a % D.size) : Int) + n * 5192296858534827628530496329220096 = _
    exact_mod_cast H
  have he : link c < 2 := Nat.mod_lt _ (by decide)
  have hb : (t.block i).ok k l h = true := ok.2 ⟨_,Nat.mod_lt _ ok.1⟩
  have e : (slotSum t D c n : Int) - n * pad = entry9 P (t.trial l h) D c := by
    simp only [slotSum,entry9,force_eq,total_eq,Nat.cast_sum]
    rw [show (n:Int) * pad = ∑ _ : Fin n, pad by simp, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => lookup_spec hh hb _ _ _ he
  exact (show (m (a % D.size) : Int) - baseShift = (slotSum t D c n : Int) - n * pad by omega).trans e

def tally9 (D : Dict) (m : Nat → Nat) (v : Stream9) :=
  total v.size fun j => Nat.mul (Nat.mod (Nat.shiftRight v.counts (Nat.mul 24 j)) 16777216)
    (force (v.index D j) m)

/-- The verified tile count pays for the bias without a second histogram scan. -/
def score9 (D : Dict) (m : Nat → Nat) (v : Stream9) (mass : Nat) : Int :=
  (tally9 D m v : Int) - (baseShift : Int) * mass

lemma score_eq {P : Roots r} {t : Family r k} {D : Dict} {m : Nat → Nat}
    (hh : 8000 ≤ 43*h) (ok : t.Valid l h) (hm : Cache P t D m) (v : Stream9)
    {mass : Nat} (hmass : total v.size (fun j => get 24 v.counts j) = mass) :
    score9 D m v mass = scan9 (fun a => entry9 P (t.trial l h) D (D.code (a % D.size))) v := by
  subst mass
  simp only [score9,tally9,force_eq,total_eq,Nat.cast_sum,mulN,Nat.cast_mul,scan9]
  rw [mul_sum,← sum_sub_distrib,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [← checkedSlot hh ok hm,mul_sub,mul_comm (baseShift:Int)]
  rfl

theorem scan_eq {P : Roots r} (op : P.ok = true) {t : Family r k} {D : Dict}
    {m : Nat → Nat} (ha : acts P t.shape) {z : Tiles9 r k} (ht : z.valid = true)
    {A : Lanes} (table : LaneSpec P t.shape k A) (hr : r ≤ 8) (hk : k ≤ 4)
    (hc : z.size < 16777216) (hh : 8000 ≤ 43*h)
    (ok : t.Valid l h) (hm : Cache P t D m) {g : Nat} {v : Stream9}
    (hv : ∃ w u, verify9 z P t.shape A D g w u v = true) :
    orbit9 (t.trial l h) (board9 g) =
      (k.factorial:ℚ)^2 * (2 * score9 D m v z.size) := by
  rw [score_eq hh ok hm v (mass_of_replay hc hv)]
  exact replay9 op ha ht table hr hk hc hv

end Erdos128.Cert9
