import Erdos128.Cert.Digits

namespace Erdos128.Cert
open Finset
set_option maxHeartbeats 1500000
variable {r k : Nat}

/-- One 16-bit lane per automorphism, in the order certified by Roots.check.
A table is indexed by the root graph, adjacency mask and internal degree. -/
abbrev Lanes := Nat → Nat → Nat

def projectMask (r m a : Nat) :=
  small r fun j => Nat.shiftLeft (Nat.mod (Nat.shiftRight m (at8 a j)) 2) j

def laneKey (r k : Nat) (s : Shape) (m d a : Nat) :=
  Nat.mod (Nat.shiftRight s.key (Nat.mul 12 (Nat.add (Nat.mul (projectMask r m a) k) d))) 4096

def packLanes (f : Nat → Nat) (L : List Nat) : Nat :=
  L.foldr (fun a t => Nat.add (f a) (Nat.shiftLeft t 16)) 0

def laneCheck (P : Roots r) (s : Shape) (k : Nat) (A : Lanes) (i : Nat) :=
  ((P.autos i).all fun a => every r fun j => at8 a j < r) &&
  every (2^r) fun m => every k fun d =>
    A i (m*k+d) == packLanes (laneKey r k s m d) (P.autos i)

def LaneSpec (P : Roots r) (s : Shape) (k : Nat) (A : Lanes) : Prop :=
  ∀ i : Fin s.count, laneCheck P s k A i = true

lemma lane_at (f : Nat → Nat) (hf : ∀ a, f a < 65536) (L : List Nat) (j : Fin L.length) :
    get 16 (packLanes f L) j = f (L.get j) := by
  induction L with
  | nil => exact Fin.elim0 j
  | cons a l ih =>
    have E : packLanes f (a::l) = f a + packLanes f l * 65536 := by
      simp only [packLanes,List.foldr_cons,addN,leftN,Nat.shiftLeft_eq]
    rw [E,get_div]
    change _ / 65536^j.val % 65536 = _
    cases j using Fin.cases with
    | zero =>
      rw [Fin.val_zero,pow_zero,Nat.div_one,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (hf a)]
      rfl
    | succ j =>
      rw [Fin.val_succ,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ (by decide),
        Nat.div_eq_of_lt (hf a),zero_add]
      specialize ih j
      rw [get_div] at ih
      exact ih

def byte (u j : Nat) := Nat.mod (Nat.shiftRight u (Nat.mul 8 j)) 256

/-- Evaluate all automorphisms together. The degrees, like the root masks,
are gathered for all vertices at once. -/
def lanes (k g M : Nat) (A : Nat → Nat) (x : Nat → Nat) :=
  force (gather k g 0 x) fun D =>
    small k fun j => force (x j) fun v =>
      A (Nat.add (Nat.mul (byte M v) k) (byte D v))

lemma mask_lt (g : Nat) (u : Nat → Nat) (v : Fin 8) (hr : r ≤ 8) :
    get 8 (gather r g 1 u) v < 2^r := by
  rw [gather_at _ _ _ _ _ hr le_rfl]
  simp only [one_mul,Nat.shiftLeft_eq]
  apply lt_of_le_of_lt (b := ∑ i : Fin r, 2^i.val)
  · apply sum_le_sum
    intro j _
    simpa using Nat.mul_le_mul_right (2^j.val) (Bool.toNat_le (adj g v (u j)))
  rw [Fin.sum_univ_eq_sum_range]
  clear hr
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ,pow_succ]; omega

lemma deg_lt (g : Nat) (x : Nat → Nat) (hk : k ≤ 4) (j : Fin k)
    (hx : ∀ a : Fin k, x a < 8) (hl : every 8 (fun v => !(adj g v v)) = true) :
    get 8 (gather k g 0 x) (x j) < k := by
  let v : Fin 8 := ⟨x j, hx j⟩
  have hv : adj g (x j) (x j) = false := Bool.not_eq_true' _ |>.mp (all_at hl v)
  change get 8 _ v < _
  rw [gather_at _ _ _ _ _ (by omega) (by decide)]
  simp only [zero_mul,Nat.shiftLeft_zero]
  have H : ∑ a : Fin k, (adj g v (x a)).toNat < ∑ _a : Fin k, (1:Nat) := by
    apply sum_lt_sum (fun a _ => Bool.toNat_le _)
    exact ⟨j,mem_univ _,by simp [v,hv]⟩
  simpa using H

lemma lanes_spec {P : Roots r} {s : Shape} {A : Lanes} (ok : LaneSpec P s k A)
    (hr : r ≤ 8) (hk : k ≤ 4) (g : Nat) (hl : every 8 (fun v => !(adj g v v)) = true)
    (u x : Nat → Nat) (hx : ∀ j : Fin k, x j < 8)
    (i : Fin s.count) (b : Fin (P.autos i).length) :
    get 16 (lanes k g (gather r g 1 u) (A i) x) b % s.modulus =
      cell r k g s (u ∘ at8 ((P.autos i).get b)) x := by
  obtain ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp (ok i)
  let M := gather r g 1 u
  let D := gather k g 0 x
  let F (j : Fin k) := A i (get 8 M (x j)*k+get 8 D (x j))
  have K (j : Fin k) (c : Fin (P.autos i).length) :
      get 16 (F j) c = laneKey r k s (get 8 M (x j)) (get 8 D (x j)) ((P.autos i).get c) := by
    have e := eq_of_beq (all_at (all_at ht ⟨_,mask_lt g u ⟨x j,hx j⟩ hr⟩)
      ⟨_,deg_lt g x hk j hx hl⟩)
    unfold F M D
    rw [e,lane_at]
    intro a
    exact (Nat.mod_lt _ (show 0 < 4096 by decide)).trans (by decide)
  simp only [lanes,force_eq,small_eq,cell,total_eq]
  change get 16 (∑ j, F j) b % s.modulus = _
  rw [digit_sum]
  · congr 1
    apply sum_congr rfl
    intro j _
    rw [K]
    let a := (P.autos i).get b
    have ha := List.all_eq_true.mp hp _ (List.get_mem (P.autos i) b)
    have e : projectMask r (get 8 M (x j)) a =
        ∑ z : Fin r, (adj g (x j) (u (at8 a z))).toNat <<< z.val := by
      rw [projectMask,small_eq,total_eq]
      refine sum_congr rfl fun z _ => ?_
      let y : Fin r := ⟨at8 a z, of_decide_eq_true (all_at ha z)⟩
      have H := mask_at g u ⟨x j,hx j⟩ hr y
      simp only [get,one_mul] at H
      exact congrArg (fun n : Nat => n <<< z.val) H
    have d := gather_at k g 0 x ⟨x j,hx j⟩ (by omega) (by decide)
    simp only [zero_mul,Nat.shiftLeft_zero] at d
    change get 12 s.key (projectMask r (get 8 M (x j)) a * k + get 8 (gather k g 0 x) (x j)) = _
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

end Erdos128.Cert
