import Erdos128.Cert.Rows

namespace Erdos128.Cert9
open Cert
set_option maxHeartbeats 2000000

/- The same radix as the certified eight-board rows, with 48 rather
than 40 magnitude bits. The Gram bound is at most 2^104. -/
def center : Int := 2^48
def pad : Int := 2^112

lemma seriesBounds {n : Nat} (f : Nat → Int) (h : ∀ t, t < n → 0 ≤ f t ∧ f t < radix) :
    0 ≤ series n f ∧ series n f < (radix:Int)^n := by
  induction n generalizing f with
  | zero => simp [series]
  | succ n ih =>
    rw [series,pow_succ']
    have := h 0 (by omega)
    have Ht := ih (fun i => f (i+1)) (fun i hi' => h _ (by omega))
    unfold radix at *
    norm_num at this Ht ⊢
    omega

def factorW (x i : Nat) : Int := get 128 x i - center
def rowW (d : Nat) (L : List Nat) (i : Nat) : Nat :=
  (pad * ones d + (L.map fun x =>
    factorW x i * ((x : Int) - center * ones d)).sum).toNat

def gramW (L : List Nat) (i j : Nat) :=
  (L.map fun x => factorW x i * factorW x j).sum

def factorsOKW (d : Nat) (L : List Nat) : Bool :=
  (L.length ≤ 256) && L.all fun x => (x < (1 <<< (128*d))) &&
    every d (fun i => get 128 x i < (1 <<< 49))

lemma wide_spec {d : Nat} {L : List Nat} (ok : factorsOKW d L = true)
    {i : Nat} (hi : i < d) :
    (rowW d L i : Int) = series d (fun j => pad + gramW L i j) ∧
    ∀ j, j < d → |gramW L i j| ≤ 2 ^ 104 := by
  simp only [factorsOKW,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have eq (l : List Nat) (hl : l ⊆ L) :
      series d (fun t => gramW l i t) =
        (l.map fun x => factorW x i * ((x : Int) - center * ones d)).sum := by
    induction l with
    | nil =>
      simp only [gramW,List.map_nil,List.sum_nil]
      simpa using series_mul d 0 (fun _ => 1)
    | cons x l ih =>
      have h := (ok.2 x (hl (by simp))).1
      rw [Nat.shiftLeft_eq, one_mul, pow_mul] at h
      have hs : series d (factorW x) = (x:Int) - center * ones d := by
        unfold factorW
        simp only [sub_eq_add_neg,series_add,series_get,Nat.mod_eq_of_lt (show x < radix^d from h)]
        have H := series_mul d (-center) (fun _ => 1)
        simp only [mul_one, series_one, neg_mul] at H
        rw [H]
      have hcons (t) : gramW (x::l) i t = factorW x i * factorW x t + gramW l i t := rfl
      simp only [hcons, series_add, series_mul, hs, ih (List.subset_of_cons_subset hl),
        List.map_cons, List.sum_cons]
  have bound (x) (hx : x ∈ L) (t) (ht : t < d) : |factorW x t| ≤ 2^48 := by
    have h : get 128 x t < 562949953421312 :=
      of_decide_eq_true (all_at (ok.2 x hx).2 ⟨t,ht⟩)
    rw [abs_le]
    unfold factorW center
    norm_num
    omega
  have hb (t) (ht : t < d) : |gramW L i t| ≤ 2 ^ 104 := by
    have aux (l : List Nat) (hl : l ⊆ L) : |gramW l i t| ≤ l.length * (2:ℤ)^96 := by
      induction l with
      | nil => simp [gramW]
      | cons x l ih =>
        have hx : x ∈ L := hl (by simp)
        have h1 := mul_le_mul (bound x hx i hi) (bound x hx t ht)
          (abs_nonneg _) (by norm_num)
        rw [← abs_mul] at h1
        change |factorW x i * factorW x t + gramW l i t| ≤ _
        rw [List.length_cons]
        push_cast
        exact (abs_add_le _ _).trans (by linarith only [h1,ih (List.subset_of_cons_subset hl)])
    have h := abs_le.mp (aux L (by rfl))
    have := ok.1
    rw [abs_le]
    norm_num at h ⊢
    omega
  have H := series_add d (fun _ => pad) (fun t => gramW L i t)
  have hc := series_mul d pad (fun _ => 1)
  simp only [mul_one,series_one] at hc
  rw [hc,eq L (by rfl)] at H
  have sz := seriesBounds (n := d) (fun t => pad + gramW L i t) fun j hj => by
    have := abs_le.mp (hb j hj)
    unfold pad radix
    norm_num at this ⊢
    omega
  refine ⟨?_,hb⟩
  unfold rowW
  rw [← H,Int.toNat_of_nonneg sz.1]

def fastWide (d : Nat) (L : List Nat) (i : Nat) :=
  unsignedRow (fun x => Nat.mod (Nat.shiftRight x (Nat.mul 128 i))
    340282366920938463463374607431768211456) (ones d) 281474976710656 5192296858534827628530496329220096 L

theorem fastWide_eq (d : Nat) (L : List Nat) (i : Nat) :
    fastWide d L i = rowW d L i := by
  rw [fastWide,unsignedRow_eq]
  rfl


end Erdos128.Cert9
