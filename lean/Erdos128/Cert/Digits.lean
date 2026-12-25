import Erdos128.Cert.Compute

namespace Erdos128.Cert
open Finset

/-- Sum a small fixed number of natural numbers without building a list. -/
def small (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | 1 => Nat.add 0 (f 0)
  | 2 => Nat.add (Nat.add 0 (f 0)) (f 1)
  | 3 => Nat.add (Nat.add (Nat.add 0 (f 0)) (f 1)) (f 2)
  | 4 => Nat.add (Nat.add (Nat.add (Nat.add 0 (f 0)) (f 1)) (f 2)) (f 3)
  | 6 => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (f 0)) (f 1))
      (f 2)) (f 3)) (f 4)) (f 5)
  | 7 => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (f 0)) (f 1))
      (f 2)) (f 3)) (f 4)) (f 5)) (f 6)
  | _ => total n f

lemma small_eq (n f) : small n f = total n f := by unfold small; split <;> rfl

def force {A : Type} (n : Nat) (f : Nat → A) : A :=
  Nat.casesOn (motive := fun _ => A) (Nat.add n 1) (f 0) f

@[simp] lemma force_eq {A : Type} (n : Nat) (f : Nat → A) : force n f = f n := rfl

lemma modN (x y : Nat) : Nat.mod x y = x % y := rfl
lemma addN (x y : Nat) : Nat.add x y = x + y := rfl
lemma leftN (x y : Nat) : Nat.shiftLeft x y = x <<< y := rfl
lemma rightN (x y : Nat) : Nat.shiftRight x y = x >>> y := rfl

lemma get_div (w x j : Nat) : get w x j = x / (2^w)^j % (2^w) := by
  simp only [get,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,pow_mul]

/-- A carry-free addition up through a specified digit. -/
lemma digit_add (w x y i : Nat) (h : ∀ j ≤ i, get w x j + get w y j < 2^w) :
    get w (x+y) i = get w x i + get w y i := by
  simp only [get_div] at *
  have H (j) (hj : j ≤ i) : (x+y)/(2^w)^j = x/(2^w)^j + y/(2^w)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul, ih (by omega)]
      rw [Nat.add_div (by positivity)]
      simp only [not_le.mpr (h j (by omega)), ite_false, Nat.add_zero]
  rw [H i le_rfl,Nat.add_mod,Nat.mod_eq_of_lt (h i le_rfl)]

lemma digit_sum {α : Type} (s : Finset α) (f : α → Nat) (w i : Nat)
    (h : ∀ j ≤ i, ∑ x ∈ s, get w (f x) j < 2^w) :
    get w (∑ x ∈ s, f x) i = ∑ x ∈ s, get w (f x) i := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty => simp [get]
  | @insert x s hx ih =>
    simp only [sum_insert hx] at h ⊢
    have aux (j) (hj : j ≤ i) := ih j (fun k hk =>
      lt_of_le_of_lt (Nat.le_add_left _ _) (h k (hk.trans hj)))
    rw [digit_add _ _ _ _ (fun j hj => by rw [aux j hj]; exact h j hj), aux i le_rfl]

lemma get_bit (w x j b : Nat) (hb : b < w) :
    (get w x j).testBit b = x.testBit (w*j+b) := by
  simp [get,Nat.shiftLeft_eq,hb]

/-- Gather a column into one bit of each of the eight row bytes. -/
def column (g x j : Nat) :=
  Nat.shiftLeft (Nat.land (Nat.shiftRight g x) 72340172838076673) j

lemma column_at (g x : Nat) (v j : Fin 8) :
    get 8 (column g x j) v = (adj g v x).toNat <<< j.val := by
  have bits : ∀ a b : Fin 8,
      (72340172838076673 : Nat).testBit (8*a.val+b.val) = decide (b.val = 0) := by
    decide +kernel
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 8
  · rw [get_bit _ _ _ _ hb]
    change (((g >>> x) &&& 72340172838076673) <<< j.val).testBit (8*v.val+b) = _
    rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.testBit_bool_toNat]
    by_cases h : j.val ≤ b
    · rw [show 8*v.val+b-j.val = 8*v.val+(b-j.val) by omega,
        bits v ⟨b-j.val, by omega⟩]
      by_cases e : b = j.val
      · subst b
        simp [adj,modN,Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow,Nat.add_comm]
      · simp [h,show b-j.val ≠ 0 by omega]
    · by_cases h' : j.val ≤ 8*v.val+b
      · have hv : 0 < v.val := by omega
        rw [show 8*v.val+b-j.val = 8*(v.val-1)+(8+b-j.val) by omega,
          bits ⟨v.val-1,by omega⟩ ⟨8+b-j.val,by omega⟩]
        simp [h,show 8+b-j.val ≠ 0 by omega]
      · simp [h,h']
  · simp only [get,Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,decide_eq_false hb,
      Bool.false_and,Nat.testBit_mul_two_pow,Nat.testBit_bool_toNat]
    simp [show b-j.val ≠ 0 by omega]

/-- With scale 1 we concatenate adjacency bits, with scale 0 we add degrees. -/
def gather (n g scale : Nat) (x : Nat → Nat) :=
  small n fun j => column g (x j) (Nat.mul scale j)

lemma gather_at (n g scale : Nat) (x : Nat → Nat) (v : Fin 8)
    (hn : n ≤ 8) (hs : scale ≤ 1) :
    get 8 (gather n g scale x) v =
      ∑ j : Fin n, (adj g v (x j)).toNat <<< (scale*j.val) := by
  rw [gather,small_eq,total_eq]
  have eq (a : Fin 8) (j : Fin n) : get 8 (column g (x j) (Nat.mul scale j.val)) a =
      (adj g a (x j)).toNat <<< (scale*j.val) :=
    column_at g _ a ⟨_, by change scale*j.val < 8; nlinarith [j.isLt]⟩
  rw [digit_sum]
  · simp only [eq]
  intro b hb
  let a : Fin 8 := ⟨b,by omega⟩
  change ∑ j : Fin n, get 8 (column _ _ _) a < _
  simp only [eq,Nat.shiftLeft_eq]
  calc
    _ ≤ ∑ j : Fin n, 2^j.val := by
      apply sum_le_sum
      intro j _
      have he : scale*j.val ≤ j.val := by nlinarith
      exact (Nat.mul_le_mul_right _ (Bool.toNat_le _)).trans
        (by simpa using Nat.pow_le_pow_right (n := 2) (by decide) he)
    _ < 2^8 := by
      rw [Fin.sum_univ_eq_sum_range]
      exact lt_of_le_of_lt (sum_le_sum_of_subset (range_mono hn))
        (show ∑ i ∈ range 8, 2^i < (2:Nat)^8 by decide)


lemma digit_unit (w a j : Nat) (hw : 0 < w) :
    get w (1 <<< (w*a)) j = if a = j then 1 else 0 := by
  rw [get_div,Nat.shiftLeft_eq,one_mul,pow_mul]
  have h : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  rcases lt_trichotomy a j with h'|h'|h'
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right h h')]
    simp [h'.ne]
  · subst a
    simp [Nat.div_self (show 0 < (2^w)^j by positivity), Nat.mod_eq_of_lt h]
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le h'.le
    rw [hi, pow_add,Nat.mul_div_cancel_left _ (by positivity)]
    cases i with
    | zero => exact False.elim (by omega)
    | succ i => simp [pow_succ]

lemma mask_at (g : Nat) (u : Nat → Nat) (v : Fin 8) (hr : r ≤ 8) (i : Fin r) :
    get 1 (get 8 (gather r g 1 u) v) i = (adj g v (u i)).toNat := by
  rw [gather_at _ _ _ _ _ hr le_rfl]
  have eq (j : Fin r) (b : Nat) :
      get 1 ((adj g v (u j)).toNat <<< (1*j.val)) b =
        if j.val = b then (adj g v (u j)).toNat else 0 := by
    cases adj g v (u j)
    · simp [get]
    exact digit_unit 1 j b (by decide)
  rw [digit_sum]
  · simp only [eq,Fin.val_inj,ite_true,sum_ite_eq',mem_univ]
  intro b hb
  let y : Fin r := ⟨b,by omega⟩
  change ∑ j : Fin r, get 1 ((adj g v (u j)).toNat <<< (1*j.val)) y.val < _
  simp only [eq,Fin.val_inj,sum_ite_eq',mem_univ,ite_true]
  exact (Bool.toNat_le _).trans_lt (by decide)

end Erdos128.Cert
