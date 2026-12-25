import Erdos128.Cert9.Linear
import Erdos128.Cert9.Tiles

namespace Erdos128.Cert9
open Cert Finset SimpleGraph
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def Block9.ix (b : Block9) (a : Nat) :=
  Nat.mod (Nat.mod (Nat.shiftRight b.index (Nat.mul 10 a)) 1024) b.dim

def Block9.ideal (b : Block9) (l h e a d : Nat) : Int :=
  gramW b.factors (b.ix a) (b.ix d) + b.base.lin 1 43 l h e (b.ix a) (b.ix d)

lemma Block9.sym (b : Block9) (l h e a d : Nat) :
    b.ideal l h e a d = b.ideal l h e d a := by
  unfold ideal gramW Block.lin
  congr 2
  · apply List.map_congr_left; intros; exact mul_comm _ _
  · congr 1
    apply List.map_congr_left
    intro c _
    unfold Cut.eval
    ring

def Block9.mat (b : Block9) (e x : Nat) :=
  if Nat.beq e 0 then b.mat0 x else b.mat1 x

def combined (b : Block9) (l h e x : Nat) :=
  Nat.sub (Nat.add (fastWide b.dim b.factors x)
    (plus b h e x (ones b.dim) SplitRow.levels))
    (minus b l h e x (ones b.dim) SplitRow.levels)

def rowOK (b : Block9) (l h e x : Nat) :=
  (plus b h e x 1 (fun _ => 32) < 2^110) &&
  (minus b l h e x 1 (fun _ => 32) < 2^110) &&
  (b.mat e x == combined b l h e x)

def Block9.ok (b : Block9) (k l h : Nat) :=
  (0 < b.dim) && factorsOKW b.dim b.factors &&
  (b.cuts.all (fun a => a.ok b.dim)) &&
  (if k == 1 then every 2 fun e => every b.dim fun x => rowOK b l h e x
   else b.lower == 0 && b.upper == 0 && b.cuts.isEmpty)

lemma digitOfSeries {d n : Nat} {f : Nat → Int}
    (hb : ∀ j, j < d → 0 ≤ f j ∧ f j < radix)
    (eq : (n:Int) = series d f) (j : Nat) (hj : j < d) : (get 128 n j : Int) = f j := by
  have sz := seriesBounds f hb
  have hs : n < radix^d := by exact_mod_cast (eq.trans_lt sz.2)
  have hd := series_get d n
  rw [Nat.mod_eq_of_lt hs,eq] at hd
  have bd (t : Nat) (_ : t < d) : 0 ≤ (get 128 n t : Int) ∧ (get 128 n t : Int) < radix := by
    rw [digit_eq]
    exact ⟨by positivity,by exact_mod_cast Nat.mod_lt _ (show 0 < radix by decide)⟩
  exact series_inj bd hb hd j hj

lemma combined_spec {b : Block9} {l h e x y : Nat} (hh : 8000 ≤ 43*h)
    (hf : factorsOKW b.dim b.factors = true)
    (ha : ∀ a ∈ b.cuts, a.ok b.dim = true) (hx : x < b.dim) (hy : y < b.dim)
    (ho : rowOK b l h e x = true) :
    (get 128 (b.mat e x) y : Int) - pad = gramW b.factors x y + b.base.lin 1 43 l h e x y := by
  obtain ⟨hg,hb⟩ := wide_spec hf hx
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ho
  let f (j : Nat) := pad + gramW b.factors x j + (plus b h e x 1 (lv j) : Int) -
    minus b l h e x 1 (lv j)
  have bound (j : Nat) (hj : j < b.dim) : 0 ≤ f j ∧ f j < radix := by
    have hp : plus b h e x 1 (lv j) < 2^110 :=
      (offsets_bound _ _ _ j).trans_lt ho.1.1
    have hn : minus b l h e x 1 (lv j) < 2^110 :=
      (offsets_bound _ _ _ j).trans_lt ho.1.2
    have hm := abs_le.mp (hb j hj)
    unfold f pad radix
    norm_num at hp hn hm ⊢
    omega
  have hp : series b.dim (fun j => (plus b h e x 1 (lv j) : Int)) =
      (plus b h e x (ones b.dim) SplitRow.levels : Int) := offsets_series _ _ _ _ ha
  have hn : series b.dim (fun j => (minus b l h e x 1 (lv j) : Int)) =
      (minus b l h e x (ones b.dim) SplitRow.levels : Int) := offsets_series _ _ _ _ ha
  have eq : (b.mat e x : Int) = series b.dim f := by
    have he : series b.dim f = (rowW b.dim b.factors x : Int) +
        plus b h e x (ones b.dim) SplitRow.levels - minus b l h e x (ones b.dim) SplitRow.levels := by
      have negs := series_mul b.dim (-1) (fun j => (minus b l h e x 1 (lv j) : Int))
      simp only [neg_one_mul,hn] at negs
      unfold f
      simp only [sub_eq_add_neg,series_add,negs,hp,hg]
    have nonneg := (seriesBounds f bound).1
    rw [he] at nonneg ⊢
    rw [ho.2,combined,fastWide_eq,subN,addN]
    omega
  rw [digitOfSeries bound eq y hy,parts b l h e x y hh]
  unfold f
  omega

/-- Only the two bridge matrices are stored. Other roots use entire
packed Gram rows evaluated directly from the short list of factors. -/
def Block9.lookup (b : Block9) (k e a d : Nat) :=
  force (b.ix a) fun x =>
    let row := if k == 1 then b.mat e x else fastWide b.dim b.factors x
    Nat.mod (Nat.shiftRight row (Nat.mul 128 (b.ix d))) 340282366920938463463374607431768211456

lemma lookup_spec {b : Block9} {k l h : Nat} (hh : 8000 ≤ 43*h)
    (ok : b.ok k l h = true) (e a d : Nat) (he : e < 2) :
    (b.lookup k e a d : Int) - pad = b.ideal l h e a d := by
  simp only [Block9.ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨hd,hf⟩,ha⟩,hm⟩ := ok
  have hi (z) : b.ix z < b.dim := Nat.mod_lt _ hd
  simp only [Block9.lookup,force_eq,Block9.ideal]
  split at hm
  · rename_i H
    simp only [H,ite_true]
    exact combined_spec hh hf ha (hi a) (hi d) (all_at (all_at hm ⟨e,he⟩) ⟨_,hi a⟩)
  · rename_i H
    simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at hm
    simp only [H,fastWide_eq,Block.lin,Block9.base,hm.1.1,hm.1.2,hm.2,
      Nat.cast_zero,zero_mul,List.map_nil,List.sum_nil,add_zero]
    obtain ⟨g,hg⟩ := wide_spec hf (hi a)
    have bound (j) (hj : j < b.dim) :
        0 ≤ pad + gramW b.factors (b.ix a) j ∧ pad + gramW b.factors (b.ix a) j < radix := by
      have := abs_le.mp (hg j hj)
      unfold pad radix
      norm_num at this ⊢
      omega
    change (get 128 (rowW b.dim b.factors (b.ix a)) (b.ix d) : Int) - pad = _
    rw [digitOfSeries bound g _ (hi d)]
    omega

variable {V : Type} [Fintype V] (G : SimpleGraph V)
variable {l h r k : Nat}

lemma ideal_sum (H : Band G 1 43 l h) {b : Block9} (ok : b.ok k l h = true)
    (f : (Fin k → V) → Nat) (E : (Fin k → V) → (Fin k → V) → Nat)
    (he : k = 1 → ∀ x y, E (fun _ => x) (fun _ => y) = edge G x y) :
    0 ≤ ∑ x, ∑ y, (b.ideal l h (E x y) (f x) (f y) : ℚ) := by
  simp only [Block9.ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have hc (c : Cut) (hmem : c ∈ b.base.cuts) : 0 < c.l ∧ 0 < c.i ∧ 0 < c.j := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hmem
    have := ok.1.2 a ha
    simp only [SplitRow.ok,Bool.and_eq_true,decide_eq_true_eq] at this
    exact ⟨this.1.1.1.1,this.1.1.1.2,this.1.1.2⟩
  simp only [Block9.ideal,Int.cast_add,sum_add_distrib]
  apply add_nonneg
  · apply list_sum_nonneg b.factors (fun a x y =>
      factorW a (b.ix (f x)) * factorW a (b.ix (f y)))
    intro a _
    simp only [Int.cast_mul, ← sum_mul_sum]
    exact mul_self_nonneg _
  · by_cases hk : k = 1
    · subst k
      let e := (Equiv.funUnique (Fin 1) V).symm
      rw [← e.sum_comp]
      apply le_trans (lin_sum G H b.base hc (fun x => b.ix (f (fun _ => x))))
      apply le_of_eq
      refine sum_congr rfl fun x _ => ?_
      rw [← e.sum_comp]
      exact sum_congr rfl fun y _ => by rw [← he rfl]; rfl
    · have ht := ok.2
      simp only [hk,beq_iff_eq,ite_false,Bool.and_eq_true,List.isEmpty_iff] at ht
      simp [Block.lin,Block9.base,ht.1.1,ht.1.2,ht.2]

structure Family (r k : Nat) where
  shape : Shape
  blocks : Nat → Block9

def Family.block (t : Family r k) (i : Nat) := t.blocks (Nat.mod i t.shape.count)

def Family.trial (t : Family r k) (l h : Nat) : Trial r k :=
  ⟨t.shape,fun i => (t.block i).ideal l h,fun i => (t.block i).sym l h⟩

def Family.Valid (t : Family r k) (l h : Nat) :=
  0 < t.shape.count ∧ ∀ i : Fin t.shape.count, (t.blocks i).ok k l h = true

theorem family_sum (H : Band G 1 43 l h) {t : Family r k} (ok : t.Valid l h) :
    0 ≤ ∑ f : Fin 9 → V, orbit9 (t.trial l h) (restrict (board G) f) := by
  rw [sampling9]
  apply mul_nonneg (by positivity)
  rw [← (unpack (A:=V) (r:=r) (k:=k)).symm.sum_comp,Fintype.sum_prod_type]
  apply sum_nonneg
  intro u _
  rw [Fintype.sum_prod_type]
  let T := t.trial l h
  change 0 ≤ ∑ x, ∑ y, (T.term (board G) u x y : ℚ)
  let a := stamp (board G) u
  let i := T.shape.select a
  by_cases ha : a = T.shape.mask i
  · simp only [Trial.term, show (stamp (board G) u == T.shape.mask
      (T.shape.select (stamp (board G) u))) = true from beq_iff_eq.mpr ha, ite_true]
    apply ideal_sum G H (b := t.block i) (ok.2 ⟨_,Nat.mod_lt _ ok.1⟩)
    rintro rfl x y
    simp [crossEdge,board,Cert.edge]
  · simp [Trial.term, show ¬ stamp (board G) u = T.shape.mask
      (T.shape.select (stamp (board G) u)) from ha]

end Erdos128.Cert9
