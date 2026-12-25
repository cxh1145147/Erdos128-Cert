import Erdos128.Cert.Lanes

namespace Erdos128.Cert9
open Cert Finset

/- At root seven there is one free vertex and the key is the mask
itself. Each action just permutes bits. Check its packed values on the
seven unit masks, then check the stored rows by linear combination. -/

private lemma project7_lt (m a : Nat) : projectMask 7 m a < 128 := by
  rw [projectMask, small_eq, total_eq]
  apply lt_of_le_of_lt (b := ∑ j : Fin 7, 2^j.val)
  · refine sum_le_sum fun j _ => ?_
    rw [leftN, Nat.shiftLeft_eq]
    have h : Nat.mod (Nat.shiftRight m (at8 a j)) 2 < 2 := Nat.mod_lt _ (by decide)
    exact (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ h)).trans (one_mul _).le
  · rw [← total_eq]
    decide

private lemma project7_sum (m a : Nat) (ha : ∀ j : Fin 7, at8 a j < 7) :
    projectMask 7 m a =
      ∑ b : Fin 7, get 1 m b * projectMask 7 (1 <<< b.val) a := by
  have bitEq (x j : Nat) : Nat.mod (Nat.shiftRight x j) 2 = get 1 x j := by
    simp [Cert.get,modN]
  have unit (b : Fin 7) (j : Nat) :
      get 1 (1 <<< b.val) j = if b.val = j then 1 else 0 := by
    simpa using digit_unit 1 b j (by decide)
  simp only [projectMask, small_eq, total_eq, bitEq, unit]
  simp only [leftN, Nat.shiftLeft_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  let i : Fin 7 := ⟨_,ha j⟩
  change get 1 m i * 2^j.val = ∑ b : Fin 7, get 1 m b *
    ((if b.val = i.val then 1 else 0) * 2^j.val)
  simp [Fin.val_inj]

private lemma pack7_sum (m : Nat) (L : List Nat)
    (hl : ∀ a ∈ L, ∀ j : Fin 7, at8 a j < 7) :
    packLanes (projectMask 7 m) L =
      ∑ b : Fin 7, get 1 m b * packLanes (projectMask 7 (1 <<< b.val)) L := by
  induction L with
  | nil => simp [packLanes]
  | cons a L ih =>
    have step (f : Nat → Nat) :
        packLanes f (a::L) = f a + packLanes f L * 2^16 := by
      simp only [packLanes,List.foldr_cons,addN,leftN,Nat.shiftLeft_eq]
    simp only [step, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul]
    rw [project7_sum m a (hl a (by simp)), ih (fun x hx => hl x (by simp [hx]))]

def basisCheck (P : Roots 7) (A : Lanes) (i : Nat) :=
  ((P.autos i).all fun a => every 7 fun j => at8 a j < 7) &&
  (every 7 fun b => A i (1 <<< b) == packLanes (projectMask 7 (1 <<< b)) (P.autos i)) &&
  every 128 fun m => A i m == small 7 (fun b => Nat.mul (get 1 m b) (A i (1 <<< b)))

theorem laneCheck_of_basis {P : Roots 7} {s : Shape} {A : Lanes} {i : Nat}
    (key : ∀ j : Fin 128, get 12 s.key j = j.val)
    (ok : basisCheck P A i = true) : laneCheck P s 1 A i = true := by
  obtain ⟨hab,hm⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hab
  have hl (a) (h : a ∈ P.autos i) (j : Fin 7) : at8 a j < 7 :=
    of_decide_eq_true (all_at (List.all_eq_true.mp ha a h) j)
  refine Bool.and_eq_true_iff.mpr ⟨ha,List.all_eq_true.mpr fun m h =>
    List.all_eq_true.mpr fun d hd => ?_⟩
  have hd0 : d = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (List.mem_range.mp hd))
  have he : laneKey 7 1 s m 0 = projectMask 7 m := by
    funext a
    simpa [laneKey, Cert.get, addN, modN, rightN] using
      key ⟨_,project7_lt m a⟩
  apply beq_iff_eq.mpr
  rw [hd0, mul_one, add_zero, he, pack7_sum m _ hl,
      eq_of_beq (all_at hm ⟨m,List.mem_range.mp h⟩), small_eq, total_eq]
  exact sum_congr rfl fun b _ => congrArg (Nat.mul _) (eq_of_beq (all_at hb b))

end Erdos128.Cert9
