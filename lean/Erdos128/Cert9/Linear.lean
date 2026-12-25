import Erdos128.Cert9.Wide
import Erdos128.Cert.Fast

namespace Erdos128.Cert9
open Cert
set_option maxHeartbeats 2500000

lemma offsets_bound (v : Nat) (f : Cut → Affine) (as : List SplitRow) (y : Nat) :
    offsets v f as 1 (lv y) ≤ offsets v f as 1 (fun _ => 32) := by
  apply Nat.add_le_add_left
  induction as with
  | nil => exact le_rfl
  | cons a as ih =>
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((Nat.mod_le _ _).trans (Nat.mod_lt _ (by decide : 0 < 32)).le)) _) ih

lemma offsets_series (v d : Nat) (f : Cut → Affine) (as : List SplitRow)
    (ha : ∀ a ∈ as, a.ok d = true) :
    series d (fun y => (offsets v f as 1 (lv y) : Int)) =
      (offsets v f as (ones d) SplitRow.levels : Int) := by
  have go (l : List SplitRow) (hl : l ⊆ as) :
      series d (fun y => (fold f 1 (lv y) l : Int)) =
        (fold f (ones d) SplitRow.levels l : Int) := by
    induction l with
    | nil =>
      simp only [fold,Nat.cast_zero]
      simpa using series_mul d 0 (fun _ => 1)
    | cons a l ih =>
      have h := ha a (hl (by simp))
      simp only [SplitRow.ok,Bool.and_eq_true,decide_eq_true_eq] at h
      have hd : series d (fun y => (lv y a : Int)) = (a.levels:Int) := by
        have hs : a.levels < radix^d := by
          simpa only [Nat.shiftLeft_eq,one_mul,pow_mul,radix] using h.1.2
        have hh (n : Nat) (t : Nat → Nat) (ht : ∀ j < n, t j = get 128 a.levels j) :
            series n (fun y => (t y : Int)) = series n (fun y => (get 128 a.levels y : Int)) := by
          suffices aux : ∀ (m : Nat) (b c : Nat → Int), (∀ j < m, b j = c j) →
              series m b = series m c from aux n _ _ fun j hj => congrArg _ (ht j hj)
          intro m
          induction m with
          | zero => intros; rfl
          | succ m ih =>
            intro b c he
            rw [series,series,he 0 (by omega),ih _ (fun i => c (i+1)) (fun i hi => he _ (by omega))]
        rw [hh d (fun y => lv y a) (fun j hj => (eq_of_beq (all_at h.2 ⟨j,hj⟩)).symm),
          series_get,Nat.mod_eq_of_lt hs]
      simp only [fold,addN,Nat.cast_add,series_add,ih (List.subset_of_cons_subset hl)]
      simp only [Affine.atPair,addN,mulN,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
        series_add,series_mul,series_one,hd]
  simp only [offsets,addN,mulN,Nat.cast_add,Nat.cast_mul,Nat.cast_one,series_add,
    series_mul,series_one,go as (by rfl)]

lemma parts (b : Block9) (l h e x y : Nat) (hh : 8000 ≤ 43*h) :
    b.base.lin 1 43 l h e x y =
      (plus b h e x 1 (lv y) : Int) - minus b l h e x 1 (lv y) := by
  have P (as : List SplitRow) : foldNat (fun c => gain c 1 43 h e x y) (as.map SplitRow.cut) =
      fold (pos h e x) 1 (lv y) as := by
    induction as with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons,foldNat,fold,ih,addN]
      congr 1
      simp only [gain,pos,Affine.atPair,lv,mulN,addN]
      ring
  have N (as : List SplitRow) : foldNat (fun c => loss c 1 43 h x y) (as.map SplitRow.cut) =
      fold (neg h x) 1 (lv y) as := by
    induction as with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons,foldNat,fold,ih,addN]
      congr 1
      simp only [loss,neg,Affine.atPair,lv,mulN,addN]
      ring
  rw [offset_parts b.base 1 43 l h e x y (by simpa using hh)]
  simp only [Block9.base,offsetPos,offsetNeg,P,N,plus,minus,offsets,addN,mulN,mul_one]

end Erdos128.Cert9
