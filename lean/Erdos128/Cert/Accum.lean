import Erdos128.Cert.Connect
import Erdos128.Cert.Fast

namespace Erdos128.Cert
open Finset
set_option maxHeartbeats 1800000
variable {r k : Nat}

def item {r k} (T : Test r k) (c : Nat) : Nat :=
  force (Nat.mod (Nat.shiftRight c 26) T.shape.count) fun i =>
    let B := T.blocks i
    let x := Nat.mod (Nat.mod (Nat.shiftRight B.index (Nat.mul 8 (aOf c))) 256) B.dim
    let y := Nat.mod (Nat.mod (Nat.shiftRight B.index (Nat.mul 8 (bOf c))) 256) B.dim
    force x fun z => Nat.mod (Nat.shiftRight (B.mat z) (Nat.mul 128 y)) 340282366920938463463374607431768211456

def accum (f : Nat → Nat) (V : Stream) :=
  total V.size fun j => Nat.mul (Nat.mod (Nat.shiftRight V.counts (Nat.mul 16 j)) 65536)
    (force (Nat.mod (Nat.shiftRight V.words (Nat.mul 32 j)) 4294967296) f)

def estimate (T : Test r k) (num den l h : Nat) (V : Stream) : Int :=
  if k == 1 then (accum (item6 T num den l h) V : Int) - 2 * bias * mass V
  else 2 * ((accum (item T) V : Int) - bias * mass V)

lemma accum_sum (f : Nat → Nat) (V : Stream) :
    (accum f V : Int) = ∑ j ∈ range V.size, (get 16 V.counts j : Int) * f (get 32 V.words j) := by
  rw [accum,total_eq,← Fin.sum_univ_eq_sum_range,Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [force_eq,mulN,Nat.cast_mul]
  rfl

lemma item6_ge (T : Test r k) (num den l h c : Nat) :
    entry T num den l h c + 2*bias ≤ (item6 T num den l h c : Int) := by
  rw [item6_eq]
  omega

lemma item_eq (T : Test r k) (ok : T.ok = true) (hk : k ≠ 1)
    (num den l h c : Nat) :
    entry T num den l h c = 2*((item T c : Int) - bias) := by
  let B := T.blocks (Nat.mod (indexOf c) T.shape.count)
  have hb : B.ok k = true := all_at (Bool.and_eq_true_iff.mp ok).2
    ⟨_,Nat.mod_lt _ (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1)⟩
  have hz := hb
  simp only [Block.ok,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    List.isEmpty_iff,hk,false_or] at hz
  obtain ⟨⟨h1,h2⟩,h3⟩ := hz.2
  have e (j) : B.value num den l h j (aOf c) (bOf c) = (item T c : Int) - bias := by
    simp only [Block.value,Block.lin,h1,h2,h3,item,force_eq]
    simp only [Nat.cast_zero,zero_mul,List.map_nil,List.sum_nil,add_zero]
    rfl
  unfold entry
  rw [force_eq]
  change (if eOf c == fOf c then 2 * B.value num den l h (eOf c) (aOf c) (bOf c)
    else B.value num den l h (eOf c) (aOf c) (bOf c) + B.value num den l h (fOf c) (bOf c) (aOf c)) = _
  rw [Block.symm hb num den l h (fOf c) (bOf c) (aOf c),e,e,two_mul]
  split <;> rfl

lemma estimate_ge {T : Test r k} (ok : T.ok = true) (num den l h : Nat) (V : Stream) (hm : MassOK V) :
    scan (entry T num den l h) V ≤ estimate T num den l h V := by
  unfold MassOK at hm
  rw [scan,estimate,hm]
  split
  · rw [accum_sum,le_sub_iff_add_le,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [mul_comm (2*bias),← mul_add]
    exact mul_le_mul_of_nonneg_left (item6_ge T num den l h _) (by positivity)
  · rename_i hne
    have hk : k ≠ 1 := by simpa using hne
    rw [accum_sum,mul_sum,← sum_sub_distrib,mul_sum]
    apply le_of_eq
    refine sum_congr rfl fun j _ => ?_
    rw [item_eq T ok hk]
    ring

end Erdos128.Cert
