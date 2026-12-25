import Erdos128.Cert9.Boards
import Erdos128.Cert.Lanes

namespace Erdos128.Cert9
open Cert Finset
set_option maxHeartbeats 2000000
variable {r k : Nat}

def cell9 (r k g : Nat) (s : Shape) (u x : Nat → Nat) :=
  (total k fun i => get 12 s.key ((total r fun j => (edge9 g (x i) (u j)).toNat <<< j)*k +
    total k fun j => (edge9 g (x i) (x j)).toNat)) % s.modulus

def byte9 (u j : Nat) := Nat.mod (Nat.shiftRight u (Nat.mul 9 j)) 512

/-- Gather a column into one bit of each of the nine rows. -/
def column_9 (g x j : Nat) :=
  Nat.shiftLeft (Nat.land (Nat.shiftRight g x) 4731607904558235517441) j

lemma column_at_9 (g x : Nat) (v j : Fin 9) :
    get 9 (column_9 g x j) v = (edge9 g v x).toNat <<< j.val := by
  have bits : ∀ a b : Fin 9,
      (4731607904558235517441 : Nat).testBit (9*a.val+b.val) = decide (b.val = 0) := by
    decide +kernel
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 9
  · rw [get_bit _ _ _ _ hb]
    change (((g >>> x) &&& 4731607904558235517441) <<< j.val).testBit (9*v.val+b) = _
    rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.testBit_bool_toNat]
    by_cases h : j.val ≤ b
    · rw [show 9*v.val+b-j.val = 9*v.val+(b-j.val) by omega,
        bits v ⟨b-j.val, by omega⟩]
      by_cases e : b = j.val
      · subst b
        simp [edge9,bit,modN,Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow,Nat.add_comm]
      · simp [h,show b-j.val ≠ 0 by omega]
    · by_cases h' : j.val ≤ 9*v.val+b
      · have hv : 0 < v.val := by omega
        rw [show 9*v.val+b-j.val = 9*(v.val-1)+(9+b-j.val) by omega,
          bits ⟨v.val-1,by omega⟩ ⟨9+b-j.val,by omega⟩]
        simp [h,show 9+b-j.val ≠ 0 by omega]
      · simp [h,h']
  · simp only [Cert.get,Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,decide_eq_false hb,
      Bool.false_and,Nat.testBit_mul_two_pow,Nat.testBit_bool_toNat]
    simp [show b-j.val ≠ 0 by omega]

/-- With scale 1 we concatenate adjacency bits, with scale 0 we add degrees. -/
def gather_9 (n g scale : Nat) (x : Nat → Nat) :=
  small n fun j => column_9 g (x j) (Nat.mul scale j)

lemma gather_at_9 (n g scale : Nat) (x : Nat → Nat) (v : Fin 9)
    (hn : n ≤ 9) (hs : scale ≤ 1) :
    get 9 (gather_9 n g scale x) v =
      ∑ j : Fin n, (edge9 g v (x j)).toNat <<< (scale*j.val) := by
  rw [gather_9,small_eq,total_eq]
  have eq (a : Fin 9) (j : Fin n) : get 9 (column_9 g (x j) (Nat.mul scale j.val)) a =
      (edge9 g a (x j)).toNat <<< (scale*j.val) :=
    column_at_9 g _ a ⟨_, by change scale*j.val < 9; nlinarith [j.isLt]⟩
  rw [digit_sum]
  · simp only [eq]
  intro b hb
  let a : Fin 9 := ⟨b,by omega⟩
  change ∑ j : Fin n, get 9 (column_9 _ _ _) a < _
  simp only [eq,Nat.shiftLeft_eq]
  calc
    _ ≤ ∑ j : Fin n, 2^j.val := by
      apply sum_le_sum
      intro j _
      have he : scale*j.val ≤ j.val := by nlinarith
      exact (Nat.mul_le_mul_right _ (Bool.toNat_le _)).trans
        (by simpa using Nat.pow_le_pow_right (n := 2) (by decide) he)
    _ < 2^9 := by
      rw [Fin.sum_univ_eq_sum_range]
      exact lt_of_le_of_lt (sum_le_sum_of_subset (range_mono hn))
        (show ∑ i ∈ range 9, 2^i < (2:Nat)^9 by decide)


lemma mask_at_9 (g : Nat) (u : Nat → Nat) (v : Fin 9) (hr : r ≤ 9) (i : Fin r) :
    get 1 (get 9 (gather_9 r g 1 u) v) i = (edge9 g v (u i)).toNat := by
  rw [gather_at_9 _ _ _ _ _ hr le_rfl]
  have eq (j : Fin r) (b : Nat) :
      get 1 ((edge9 g v (u j)).toNat <<< (1*j.val)) b =
        if j.val = b then (edge9 g v (u j)).toNat else 0 := by
    cases edge9 g v (u j)
    · simp [Cert.get]
    exact digit_unit 1 j b (by decide)
  rw [digit_sum]
  · simp only [eq,Fin.val_inj,ite_true,sum_ite_eq',mem_univ]
  intro b hb
  let y : Fin r := ⟨b,by omega⟩
  change ∑ j : Fin r, get 1 ((edge9 g v (u j)).toNat <<< (1*j.val)) y.val < _
  simp only [eq,Fin.val_inj,sum_ite_eq',mem_univ,ite_true]
  exact (Bool.toNat_le _).trans_lt (by decide)

/-- Evaluate all automorphisms together. The degrees, like the root masks,
are gathered for all vertices at once. -/
def lanes_9 (k g M : Nat) (A : Nat → Nat) (x : Nat → Nat) :=
  force (gather_9 k g 0 x) fun D =>
    small k fun j => force (x j) fun v =>
      A (Nat.add (Nat.mul (byte9 M v) k) (byte9 D v))

lemma mask_lt_9 (g : Nat) (u : Nat → Nat) (v : Fin 9) (hr : r ≤ 9) :
    get 9 (gather_9 r g 1 u) v < 2^r := by
  rw [gather_at_9 _ _ _ _ _ hr le_rfl]
  simp only [one_mul,Nat.shiftLeft_eq]
  apply lt_of_le_of_lt (b := ∑ i : Fin r, 2^i.val)
  · apply sum_le_sum
    intro j _
    simpa using Nat.mul_le_mul_right (2^j.val) (Bool.toNat_le (edge9 g v (u j)))
  rw [Fin.sum_univ_eq_sum_range]
  clear hr
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ,pow_succ]; omega

lemma deg_lt_9 (g : Nat) (x : Nat → Nat) (hk : k ≤ 4) (j : Fin k)
    (hx : ∀ a : Fin k, x a < 9) (hl : every 9 (fun v => !(edge9 g v v)) = true) :
    get 9 (gather_9 k g 0 x) (x j) < k := by
  let v : Fin 9 := ⟨x j, hx j⟩
  have hv : edge9 g (x j) (x j) = false := Bool.not_eq_true' _ |>.mp (all_at hl v)
  change get 9 _ v < _
  rw [gather_at_9 _ _ _ _ _ (by omega) (by decide)]
  simp only [zero_mul,Nat.shiftLeft_zero]
  have H : ∑ a : Fin k, (edge9 g v (x a)).toNat < ∑ _a : Fin k, (1:Nat) := by
    apply sum_lt_sum (fun a _ => Bool.toNat_le _)
    exact ⟨j,mem_univ _,by simp [v,hv]⟩
  simpa using H

lemma lanes_spec_9 {P : Roots r} {s : Shape} {A : Lanes} (ok : LaneSpec P s k A)
    (hr : r ≤ 9) (hk : k ≤ 4) (g : Nat) (hl : every 9 (fun v => !(edge9 g v v)) = true)
    (u x : Nat → Nat) (hx : ∀ j : Fin k, x j < 9)
    (i : Fin s.count) (b : Fin (P.autos i).length) :
    get 16 (lanes_9 k g (gather_9 r g 1 u) (A i) x) b % s.modulus =
      cell9 r k g s (u ∘ at8 ((P.autos i).get b)) x := by
  obtain ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp (ok i)
  let M := gather_9 r g 1 u
  let D := gather_9 k g 0 x
  let F (j : Fin k) := A i (get 9 M (x j)*k+get 9 D (x j))
  have K (j : Fin k) (c : Fin (P.autos i).length) :
      get 16 (F j) c = laneKey r k s (get 9 M (x j)) (get 9 D (x j)) ((P.autos i).get c) := by
    have e := eq_of_beq (all_at (all_at ht ⟨_,mask_lt_9 g u ⟨x j,hx j⟩ hr⟩)
      ⟨_,deg_lt_9 g x hk j hx hl⟩)
    unfold F M D
    rw [e,lane_at]
    intro a
    exact (Nat.mod_lt _ (show 0 < 4096 by decide)).trans (by decide)
  simp only [lanes_9,force_eq,small_eq,cell9,total_eq]
  change get 16 (∑ j, F j) b % s.modulus = _
  rw [digit_sum]
  · congr 1
    apply sum_congr rfl
    intro j _
    rw [K]
    let a := (P.autos i).get b
    have ha := List.all_eq_true.mp hp _ (List.get_mem (P.autos i) b)
    have e : projectMask r (get 9 M (x j)) a =
        ∑ z : Fin r, (edge9 g (x j) (u (at8 a z))).toNat <<< z.val := by
      rw [projectMask,small_eq,total_eq]
      refine sum_congr rfl fun z _ => ?_
      let y : Fin r := ⟨at8 a z, of_decide_eq_true (all_at ha z)⟩
      have H := mask_at_9 g u ⟨x j,hx j⟩ hr y
      simp only [Cert.get,one_mul] at H
      exact congrArg (fun n : Nat => n <<< z.val) H
    have d := gather_at_9 k g 0 x ⟨x j,hx j⟩ (by omega) (by decide)
    simp only [zero_mul,Nat.shiftLeft_zero] at d
    change get 12 s.key (projectMask r (get 9 M (x j)) a * k + get 9 (gather_9 k g 0 x) (x j)) = _
    rw [e,d]
    rfl
  intro t ht'
  let c : Fin (P.autos i).length := ⟨t,lt_of_le_of_lt ht' b.isLt⟩
  calc
    _ ≤ ∑ _j : Fin k, (4096:Nat) := by
      apply sum_le_sum
      intro j _
      change get 16 (F j) c ≤ _
      rw [K]
      exact (Nat.mod_lt _ (show 0 < 4096 by decide)).le
    _ < 2^16 := by simp; omega

end Erdos128.Cert9
