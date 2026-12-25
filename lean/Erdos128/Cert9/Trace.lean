import Erdos128.Cert9.Tiles
import Erdos128.Cert9.Gather

namespace Erdos128.Cert9
open Cert Finset
set_option maxHeartbeats 2000000
variable {r k : Nat}

/-- One dictionary entry covers an entire root stabilizer. Each side
stores the additive flag key in every automorphism lane, before reduction.
The two ten-bit coordinates need only name these packed vectors. -/
structure Dict where
  size : Nat
  code : Nat → Nat
  vec : Nat → Nat → Nat

def root (c : Nat) := Nat.shiftRight c 21
def link (c : Nat) := Nat.mod (Nat.shiftRight c 20) 2
def fstKey (c : Nat) := Nat.mod (Nat.shiftRight c 10) 1024
def sndKey (c : Nat) := Nat.mod c 1024

structure Stream9 where
  size : Nat
  words : Nat
  counts : Nat

def Stream9.index (v : Stream9) (d : Dict) (a : Nat) :=
  Nat.mod (Nat.mod (Nat.shiftRight v.words (Nat.mul 24 a)) 16777216) d.size

def side (a p j : Nat) := at9 p (a+j)
def normRoot (p q j : Nat) := at9 p (at8 q j)
def linkAt (k g x y : Nat) := if k == 1 then bit g x y else 0

def matchPair (X Y U V : Nat) :=
  (Nat.beq X U && Nat.beq Y V) || (Nat.beq X V && Nat.beq Y U)

/-- Reject a bad normalization, a wrong bridge bit, or any wrong lane
by routing this tile to the first forbidden count digit. -/
def accepts (s : Shape) (A : Lanes) (D : Dict) (r k g p q c : Nat) :=
  force (root c) fun i =>
  force (gather_9 r g 1 (normRoot p q)) fun M =>
    (i < s.count) &&
    (every r fun a => Nat.beq (byte9 M (normRoot p q a)) (byte (s.mask i) a)) &&
    (Nat.beq (linkAt k g (side r p 0) (side (r+k) p 0)) (link c)) &&
    (Nat.beq (linkAt k g (side (r+k) p 0) (side r p 0)) (link c)) &&
    matchPair (lanes_9 k g M (A i) (side r p)) (lanes_9 k g M (A i) (side (r+k) p))
      (D.vec i (fstKey c)) (D.vec i (sndKey c))

def locate (t : Tiles9 r k) (P : Roots r) (s : Shape) (A : Lanes) (D : Dict)
    (g W U : Nat) (v : Stream9) (j : Nat) :=
  force (get 13 W j) fun w =>
  force (get 10 U j) fun a =>
  force (t.word j) fun p =>
  force (P.word w) fun q =>
  force (D.code (v.index D a)) fun c =>
    if (w < r.factorial) && accepts s A D r k g p q c then a else v.size

def verify9 (t : Tiles9 r k) (P : Roots r) (s : Shape) (A : Lanes) (D : Dict)
    (g W U : Nat) (v : Stream9) :=
  (every 9 fun a => !(edge9 g a a)) &&
  (v.counts < 1 <<< (24*v.size)) &&
  (total t.size (fun j => Nat.shiftLeft 1 (Nat.mul 24 (locate t P s A D g W U v j))) == v.counts)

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
