import Erdos128.Cert.Classification
import Mathlib.Tactic.LinearCombination

namespace Erdos128.Cert
set_option maxHeartbeats 1500000

/- Kronecker substitution. The bias in a factor digit is 2^40, that in
a matrix digit is 2^100. The bound is checked before extracting digits. -/
def radix : Nat := 2^128
def unitBias : Int := 2^40
def bias : Int := 2^100
def series : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => f 0 + (radix : Int) * series n (fun i => f (i+1))

lemma digit_eq (x i : Nat) : get 128 x i = x / radix^i % radix := by
  simp only [get, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, radix, pow_mul]

lemma series_get (n x : Nat) :
    series n (fun i => (get 128 x i : Int)) = (↑(x % radix^n) : Int) := by
  induction n generalizing x with
  | zero => simp [series]
  | succ n ih =>
    have e (i : Nat) : get 128 x (i+1) = get 128 (x/radix) i := by
      rw [digit_eq, digit_eq, pow_succ', Nat.div_div_eq_div_mul]
    rw [series, pow_succ', Nat.mod_mul]
    simp only [e, ih]
    simp only [digit_eq, pow_zero, Nat.div_one, Nat.cast_add, Nat.cast_mul]

lemma series_inj {n : Nat} {f g : Nat → Int}
    (hf : ∀ i, i < n → 0 ≤ f i ∧ f i < radix)
    (hg : ∀ i, i < n → 0 ≤ g i ∧ g i < radix)
    (h : series n f = series n g) : ∀ i, i < n → f i = g i := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    rw [series,series] at h
    have e : f 0 = g 0 := by
      have := congrArg (fun x : Int => x % radix) h
      simpa only [Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (hf 0 (by omega)).1 (hf 0 (by omega)).2,
        Int.emod_eq_of_lt (hg 0 (by omega)).1 (hg 0 (by omega)).2] using this
    rw [e] at h
    have ht := mul_left_cancel₀ (show (radix : Int) ≠ 0 by decide) (add_left_cancel h)
    rintro (_|i) hi
    · exact e
    · exact ih (fun j hj => hf (j+1) (by omega)) (fun j hj => hg (j+1) (by omega)) ht i (by omega)

lemma series_add (n : Nat) (f g : Nat → Int) :
    series n (fun i => f i + g i) = series n f + series n g := by
  induction n generalizing f g with
  | zero => simp [series]
  | succ n ih =>
    simp only [series,ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

lemma series_mul (n : Nat) (a : Int) (f : Nat → Int) :
    series n (fun i => a * f i) = a * series n f := by
  induction n generalizing f with
  | zero => simp [series]
  | succ n ih =>
    simp only [series, ih (fun i => f (i+1))]
    ring

def ones (n : Nat) := (((1 : Nat) <<< (128*n))-1) / (radix-1)

lemma series_one (n : Nat) : series n (fun _ => 1) = (ones n : Int) := by
  have hr : 1 < radix := by decide
  have eq : (radix - 1) * (series n fun _ => 1) = (radix:Int)^n - 1 := by
    induction n with
    | zero => simp [series]
    | succ n ih =>
      rw [series, pow_succ]
      linear_combination (radix:Int) * ih
  have hs : 0 ≤ series n fun _ => 1 := by
    clear eq
    induction n with
    | zero => simp [series]
    | succ n ih => rw [series]; exact add_nonneg (by decide) (mul_nonneg (by decide) ih)
  have hn : (radix - 1) * (series n fun _ => 1).toNat = radix^n - 1 := by
    have : 1 ≤ radix^n := Nat.one_le_pow _ _ (by omega)
    apply Int.ofNat_inj.mp
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub this, Int.toNat_of_nonneg hs]
    push_cast
    exact eq
  unfold ones
  rw [Nat.shiftLeft_eq,one_mul,pow_mul]
  change _ = (↑((radix^n - 1) / (radix-1)) : Int)
  rw [← hn,Nat.mul_div_cancel_left _ (by omega),Int.toNat_of_nonneg hs]

def factor (x i : Nat) : Int := get 128 x i - unitBias
def row (d : Nat) (L : List Nat) (i : Nat) : Nat :=
  (bias * ones d + (L.map fun x =>
    factor x i * ((x : Int) - unitBias * ones d)).sum).toNat

def gram (L : List Nat) (i j : Nat) :=
  (L.map fun x => factor x i * factor x j).sum

def factorsOK (d : Nat) (L : List Nat) : Bool :=
  (L.length ≤ 256) && L.all fun x => (x < (1 <<< (128*d))) &&
    every d (fun i => get 128 x i < (1 <<< 41))

lemma row_spec {d : Nat} {L : List Nat} (ok : factorsOK d L = true)
    {i j : Nat} (hi : i < d) (hj : j < d) :
    (get 128 (row d L i) j : Int) - bias = gram L i j := by
  simp only [factorsOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have eq (l : List Nat) (hl : l ⊆ L) :
      series d (fun t => gram l i t) =
        (l.map fun x => factor x i * ((x : Int) - unitBias * ones d)).sum := by
    induction l with
    | nil =>
      simp only [gram,List.map_nil,List.sum_nil]
      simpa using series_mul d 0 (fun _ => 1)
    | cons x l ih =>
      have h := (ok.2 x (hl (by simp))).1
      rw [Nat.shiftLeft_eq, one_mul, pow_mul] at h
      have hs : series d (factor x) = (x:Int) - unitBias * ones d := by
        unfold factor
        simp only [sub_eq_add_neg,series_add,series_get,Nat.mod_eq_of_lt (show x < radix^d from h)]
        have H := series_mul d (-unitBias) (fun _ => 1)
        simp only [mul_one, series_one, neg_mul] at H
        rw [H]
      have hcons (t) : gram (x::l) i t = factor x i * factor x t + gram l i t := rfl
      simp only [hcons, series_add, series_mul, hs, ih (List.subset_of_cons_subset hl),
        List.map_cons, List.sum_cons]
  have bound (x) (hx : x ∈ L) (t) (ht : t < d) : |factor x t| ≤ 2^40 := by
    have h : get 128 x t < 2199023255552 :=
      of_decide_eq_true (all_at (ok.2 x hx).2 ⟨t,ht⟩)
    rw [abs_le]
    unfold factor unitBias
    norm_num
    omega
  have hb (t) (ht : t < d) : 0 ≤ bias + gram L i t ∧ bias + gram L i t < radix := by
    have aux (l : List Nat) (hl : l ⊆ L) : |gram l i t| ≤ l.length * (2:ℤ)^80 := by
      induction l with
      | nil => simp [gram]
      | cons x l ih =>
        have hx : x ∈ L := hl (by simp)
        have h1 := mul_le_mul (bound x hx i hi) (bound x hx t ht)
          (abs_nonneg _) (by norm_num)
        rw [← abs_mul] at h1
        change |factor x i * factor x t + gram l i t| ≤ _
        rw [List.length_cons]
        push_cast
        exact (abs_add_le _ _).trans (by linarith only [h1,ih (List.subset_of_cons_subset hl)])
    have h := abs_le.mp (aux L (by rfl))
    have := ok.1
    unfold bias radix
    norm_num at h ⊢
    omega
  have H := series_add d (fun _ => bias) (fun t => gram L i t)
  have hc := series_mul d bias (fun _ => 1)
  simp only [mul_one,series_one] at hc
  rw [hc,eq L (by rfl)] at H
  have size {n : Nat} (f : Nat → Int) (h : ∀ t, t < n → 0 ≤ f t ∧ f t < radix) :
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
  have sz := size (n:=d) (fun t => bias + gram L i t) hb
  let R := row d L i
  have hr : (R:Int) = series d (fun t => bias + gram L i t) := by
    unfold R row
    rw [← H,Int.toNat_of_nonneg sz.1]
  have hr' : R < radix^d := by exact_mod_cast (hr.trans_lt sz.2)
  have hd := series_get d R
  rw [Nat.mod_eq_of_lt hr',hr] at hd
  have bd (t : Nat) (_ : t < d) : 0 ≤ (get 128 R t : Int) ∧ (get 128 R t : Int) < radix := by
    rw [digit_eq]
    exact ⟨by positivity,by exact_mod_cast Nat.mod_lt _ (show 0 < radix by decide)⟩
  have := series_inj bd hb hd j hj
  change (get 128 R j : Int) - bias = _
  omega

end Erdos128.Cert
