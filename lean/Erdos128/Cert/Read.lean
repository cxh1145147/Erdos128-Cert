import Erdos128.Cert.Trace
import Erdos128.Cert.Sound

namespace Erdos128.Cert
open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

variable {r k : Nat}

def indexOf (c : Nat) := Nat.shiftRight c 26
def eOf (c : Nat) := Nat.mod (Nat.shiftRight c 25) 2
def fOf (c : Nat) := Nat.mod (Nat.shiftRight c 24) 2
def aOf (c : Nat) := Nat.mod (Nat.shiftRight c 12) 4096
def bOf (c : Nat) := Nat.mod c 4096

theorem unpack_code (i e f a b : Nat) (he : e < 2) (hf : f < 2)
    (ha : a < 4096) (hb : b < 4096) :
    let c := code i e f a b
    indexOf c = i ∧ eOf c = e ∧ fOf c = f ∧ aOf c = a ∧ bOf c = b := by
  let c := (i*67108864 + (e*33554432 + (f*16777216 + (a*4096+b))))
  have eq : code i e f a b = c := by
    simp only [code,addN,leftN,Nat.shiftLeft_eq]
    rfl
  rw [eq]
  simp only [indexOf,eOf,fOf,aOf,bOf,rightN,modN,Nat.shiftRight_eq_div_pow]
  unfold c
  norm_num
  omega

lemma Block.symm {b : Block} (ok : b.ok k = true) (num den l h e a d : Nat) :
    b.value num den l h e a d = b.value num den l h e d a := by
  simp only [Block.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
  have h1 := ok.1.1.1.1
  have h2 := ok.1.1.1.2
  have h3 := ok.1.1.2
  have hi (x) : b.ix x < b.dim := Nat.mod_lt _ h1
  have hm (x) : b.mat (b.ix x) = row b.dim b.factors (b.ix x) :=
    eq_of_beq (all_at h3 ⟨_,hi x⟩)
  unfold Block.value
  simp only [hm,row_spec h2 (hi a) (hi d),row_spec h2 (hi d) (hi a),gram,Block.lin]
  congr 2
  · apply List.map_congr_left; intros; exact mul_comm _ _
  · congr 1
    apply List.map_congr_left
    intro c _
    unfold Cut.eval
    ring

lemma Block.ignore {b : Block} (ok : b.ok k = true) (hk : k ≠ 1) (num den l h e a d : Nat) :
    b.value num den l h e a d = b.value num den l h 0 a d := by
  simp only [Block.ok,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    List.isEmpty_iff,hk,false_or] at ok
  obtain ⟨⟨h1,h2⟩,h3⟩ := ok.2
  simp [Block.value,Block.lin,h1,h2,h3]

def entry (T : Test r k) (num den l h c : Nat) : Int :=
  force (Nat.mod (indexOf c) T.shape.count) fun i =>
    let b := T.blocks i
    let x := aOf c
    let y := bOf c
    if eOf c == fOf c then
      2 * b.value num den l h (eOf c) x y
    else b.value num den l h (eOf c) x y + b.value num den l h (fOf c) y x

lemma entry_code (T : Test r k) (ok : T.ok = true) (num den l h i e f a b : Nat)
    (hi : i < T.shape.count) (he : e < 2) (hf : f < 2)
    (ha : a < 4096) (hb : b < 4096) :
    entry T num den l h (code i e f a b) =
      (T.blocks i).value num den l h e a b + (T.blocks i).value num den l h f b a := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := unpack_code i e f a b he hf ha hb
  simp only [entry,force_eq,modN,Nat.mod_eq_of_lt hi,h1,h2,h3,h4,h5,beq_iff_eq]
  split
  · subst f
    have hz := all_at (Bool.and_eq_true_iff.mp ok).2 ⟨_,hi⟩
    rw [two_mul,Block.symm hz num den l h e b a]
  · rfl


lemma entry_ordered (T : Test r k) (ok : T.ok = true) (num den l h i e f a b : Nat)
    (hi : i < T.shape.count) (he : e < 2) (hf : f < 2)
    (ha : a < 4096) (hb : b < 4096) :
    entry T num den l h (ordered i e f a b) =
      (T.blocks i).value num den l h e a b + (T.blocks i).value num den l h f b a := by
  unfold ordered
  split
  · exact entry_code T ok num den l h i e f a b hi he hf ha hb
  · rw [entry_code T ok num den l h i f e b a hi hf he hb ha,add_comm]

def scan (f : Nat → Int) (V : Stream) : Int :=
  ∑ j ∈ range V.size, (get 16 V.counts j : Int) * f (get 32 V.words j)

/-- Every event contributes exactly one unit to its verified slot.
The bound on the total number of events excludes carries, including
into the error digit. The equality holds for every integer evaluator. -/
theorem counted {α : Type} [Fintype α] (V : Stream) (loc : α → Nat) (f : Nat → Int)
    (hcard : Fintype.card α < 65536)
    (hsize : V.counts < 1 <<< (16 * V.size))
    (heq : ∑ a, 1 <<< (16 * loc a) = V.counts) (g : α → Int)
    (hit : ∀ a, loc a < V.size → f (get 32 V.words (loc a)) = g a) :
    scan f V = ∑ a, g a := by
  have hl (a) : loc a < V.size := by
    by_contra! h
    have H : 1 <<< (16*loc a) ≤ V.counts :=
      heq ▸ single_le_sum (f := fun b => 1 <<< (16*loc b)) (fun _ _ => Nat.zero_le _) (mem_univ a)
    simp only [Nat.shiftLeft_eq,one_mul] at H hsize
    exact (not_le.mpr (H.trans_lt hsize)) (Nat.pow_le_pow_right (by decide) (by omega))
  have digit (j) : get 16 V.counts j = ∑ a, if loc a = j then 1 else 0 := by
    rw [← heq,digit_sum]
    · simp only [digit_unit 16 _ _ (by decide)]
    intro b _
    simp only [digit_unit 16 _ _ (by decide)]
    apply lt_of_le_of_lt (b := ∑ _a : α, (1:Nat))
    · exact sum_le_sum fun a _ => by split <;> decide
    simpa using hcard
  unfold scan
  simp only [digit,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp [hl a,hit a (hl a)]

/-- The sum of the multiplicities is needed to remove the bias. Each
contribution is 1 modulo 2^16-1, and their number is below the modulus. -/
def mass (V : Stream) := V.counts % 65535

def MassOK (V : Stream) :=
  (mass V : Int) = ∑ j ∈ range V.size, (get 16 V.counts j : Int)

lemma counted_mass {α : Type} [Fintype α] (V : Stream) (loc : α → Nat)
    (hc : Fintype.card α < 65535) (hs : V.counts < 1 <<< (16*V.size))
    (eq : ∑ a, 1 <<< (16 * loc a) = V.counts) : MassOK V := by
  have one (j : Nat) : (1 <<< (16*j)) % 65535 = 1 := by
    rw [Nat.shiftLeft_eq,one_mul,pow_mul,Nat.pow_mod]
    simp
  have m : mass V = Fintype.card α := by
    rw [mass,← eq,sum_nat_mod]
    simp [one,Nat.mod_eq_of_lt hc]
  have h := counted V loc (fun _ => 1) (by omega) hs eq (fun _ => 1) (fun _ _ => rfl)
  unfold MassOK
  rw [m]
  simpa [scan] using h.symm

end Erdos128.Cert
