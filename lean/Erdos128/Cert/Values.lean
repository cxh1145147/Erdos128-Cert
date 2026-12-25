import Erdos128.Cert.Split
import Erdos128.Cert.Packed

open Finset SimpleGraph
open scoped Classical
namespace Erdos128.Cert
set_option maxHeartbeats 2000000

/-- Signed weights in [-l,l] encoded by translating the interval to start at zero. -/
structure Cut where
  weight : Nat
  l : Nat
  i : Nat
  j : Nat
  pattern : Nat

def Cut.z (c : Cut) (x : Nat) : Int :=
  ↑(get 5 c.pattern x % (2*c.l+1)) - (c.l : Int)

def Cut.eval (c : Cut) (num den h e x y : Nat) : Int :=
  let a := c.z x
  let b := c.z y
  let l : Int := c.l
  let i : Int := c.i
  let j : Int := c.j
  let t := i*j
  let u := i*i*l*l+j*j*a*b
  c.weight * ((den : Int) * (1000*t*e*(a+l)*(b+l) + h*(u-t*l*(a+b))) -
    8000 * (num : Int) * (t*(l*l+a*b)+u))

structure Block where
  dim : Nat
  index : Nat
  factors : List Nat
  mat : Nat → Nat
  lower : Nat
  upper : Nat
  cuts : List Cut

def Block.ix (b : Block) (x : Nat) := get 8 b.index x % b.dim

def Block.lin (b : Block) (num den l h e x y : Nat) : Int :=
  (b.lower : Int) * (1000*(e:Int)-l) + (b.upper : Int)*(h-1000*(e:Int)) +
    (b.cuts.map fun c => c.eval num den h e x y).sum

def Block.ok (b : Block) (k : Nat) : Bool :=
  (0 < b.dim) && factorsOK b.dim b.factors &&
  every b.dim (fun i => b.mat i == row b.dim b.factors i) &&
  (b.cuts.all fun c => (0 < c.l) && (0 < c.i) && (0 < c.j)) &&
  ((k == 1) || (b.lower == 0 && b.upper == 0 && b.cuts.isEmpty))

def Block.value (b : Block) (num den l h e a d : Nat) : Int :=
  let x := b.ix a
  let y := b.ix d
  (get 128 (b.mat x) y : Int) - bias + b.lin num den l h e x y

lemma Cut.identity (c : Cut) (hl : 0 < c.l) (hi : 0 < c.i) (hj : 0 < c.j)
    (num den h e x y : Nat) :
    (c.eval num den h e x y : ℚ) = (c.weight : ℚ) * (1000*c.i*c.j*(c.l:ℚ)^2) *
      splitTerm num den (h/1000) ((c.i:ℚ)/c.j) e ((c.z x:ℚ)/c.l) ((c.z y:ℚ)/c.l) := by
  simp only [Cut.eval, splitTerm]
  push_cast
  field_simp
  ring

variable {V : Type} [Fintype V] (G : SimpleGraph V)
structure Band (num den l h : Nat) : Prop where
  low : (l:ℚ) * (Fintype.card V : ℚ)^2 ≤ 2000 * (G.edgeSet.ncard:ℚ)
  high : 2000 * (G.edgeSet.ncard:ℚ) ≤ (h:ℚ) * (Fintype.card V : ℚ)^2
  bad : ¬ FractionalGood G num den

noncomputable def edge (x y : V) := (decide (G.Adj x y)).toNat

omit [Fintype V] in
@[simp] lemma edge_cast (x y : V) : (edge G x y : ℚ) = arc G x y := by
  by_cases h : G.Adj x y <;> simp [edge, arc,h]

variable {num den l h : Nat}

lemma cut_sum (H : Band G num den l h) (c : Cut) (hl : 0 < c.l) (hi : 0 < c.i) (hj : 0 < c.j)
    (f : V → Nat) :
    0 ≤ ∑ x, ∑ y, (c.eval num den h (edge G x y) (f x) (f y) : ℚ) := by
  have box (x : V) : -1 ≤ (c.z (f x) : ℚ) / c.l ∧ (c.z (f x) : ℚ) / c.l ≤ 1 := by
    have hm := Nat.mod_lt (get 5 c.pattern (f x)) (show 0 < 2*c.l+1 by omega)
    rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity),neg_one_mul,one_mul]
    have bz : -(c.l:ℤ) ≤ c.z (f x) ∧ c.z (f x) ≤ (c.l:ℤ) := by
      unfold Cut.z
      omega
    exact_mod_cast bz
  have U : 2*(G.edgeSet.ncard:ℚ) ≤ (h:ℚ)/1000 * (Fintype.card V:ℚ)^2 := by
    linarith only [H.high]
  simp only [c.identity hl hi hj, edge_cast, ← mul_sum]
  exact mul_nonneg (by positivity) (split_nonneg G H.bad U (by positivity) _ box)

lemma list_sum_nonneg {A B : Type} [Fintype A] (L : List B) (f : B → A → A → ℤ)
    (ok : ∀ b ∈ L, 0 ≤ ∑ x, ∑ y, (f b x y : ℚ)) :
    0 ≤ ∑ x, ∑ y, (↑(L.map fun b => f b x y).sum : ℚ) := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,sum_add_distrib]
    exact add_nonneg (ok b (by simp)) (ih fun a ha => ok a (by simp [ha]))

lemma lin_sum (H : Band G num den l h) (b : Block)
    (hc : ∀ c ∈ b.cuts, 0 < c.l ∧ 0 < c.i ∧ 0 < c.j) (f : V → Nat) :
    0 ≤ ∑ x, ∑ y, (b.lin num den l h (edge G x y) (f x) (f y) : ℚ) := by
  unfold Block.lin
  simp only [Int.cast_add,sum_add_distrib]
  refine add_nonneg ?_ (list_sum_nonneg b.cuts (fun c x y => c.eval num den h (edge G x y)
    (f x) (f y)) (fun c h' => cut_sum G H c (hc c h').1 (hc c h').2.1 (hc c h').2.2 f))
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast, edge_cast,
    ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, arc_sum]
  exact add_nonneg (mul_nonneg (by positivity) (by linarith only [H.low]))
    (mul_nonneg (by positivity) (by linarith only [H.high]))

lemma value_sum (H : Band G num den l h) {k : Nat} (b : Block) (ok : b.ok k = true)
    (f : (Fin k → V) → Nat) (E : (Fin k → V) → (Fin k → V) → Nat)
    (he : k = 1 → ∀ x y, E (fun _ => x) (fun _ => y) = edge G x y) :
    0 ≤ ∑ x, ∑ y, (b.value num den l h (E x y) (f x) (f y) : ℚ) := by
  simp only [Block.ok,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨hd,hf⟩,hm⟩,hc⟩,hk⟩ := ok
  have hi (x) : b.ix (f x) < b.dim := Nat.mod_lt _ hd
  have eq (x y) : b.value num den l h (E x y) (f x) (f y) =
      gram b.factors (b.ix (f x)) (b.ix (f y)) +
        b.lin num den l h (E x y) (b.ix (f x)) (b.ix (f y)) := by
    have e : b.mat (b.ix (f x)) = row b.dim b.factors (b.ix (f x)) :=
      eq_of_beq (all_at hm ⟨_,hi x⟩)
    simp only [Block.value,e,row_spec hf (hi x) (hi y)]
  simp only [eq,Int.cast_add,sum_add_distrib]
  apply add_nonneg
  · apply list_sum_nonneg b.factors (fun a x y =>
      factor a (b.ix (f x)) * factor a (b.ix (f y)))
    intro a _
    simp only [Int.cast_mul, ← sum_mul_sum]
    exact mul_self_nonneg _
  · rcases hk with heq|⟨⟨h₁,h₂⟩,h₃⟩
    · subst k
      let e := (Equiv.funUnique (Fin 1) V).symm
      rw [← e.sum_comp]
      apply le_trans (lin_sum G H b (by simpa [and_assoc] using hc)
        (fun x => b.ix (f (fun _ => x))))
      apply le_of_eq
      refine sum_congr rfl fun x _ => ?_
      rw [← e.sum_comp]
      exact sum_congr rfl fun y _ => by rw [← he rfl]; rfl
    · simp [Block.lin,h₁,h₂,h₃]

end Erdos128.Cert
