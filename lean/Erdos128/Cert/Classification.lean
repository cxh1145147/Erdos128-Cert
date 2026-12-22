import Erdos128.Basic
import Mathlib.Data.Fintype.Perm

namespace Erdos128.Cert
open SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 2000000

def get (w x i : Nat) := (x >>> (w*i)) % (1 <<< w)
def adj (g i j : Nat) := decide (Nat.mod (Nat.shiftRight g (Nat.add (Nat.mul 8 i) j)) 2 = 1)
def at8 (p i : Nat) := Nat.mod (Nat.shiftRight p (Nat.mul 3 i)) 8
def every (n : Nat) (f : Nat → Bool) := (List.range n).all f

lemma all_at {n f} (h : every n f = true) (i : Fin n) : f i = true :=
  List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt)

def permOK (n p : Nat) := every n fun i =>
  (at8 p i < n) && (at8 (p >>> 24) (at8 p i) == i)

noncomputable def toPerm {n p : Nat} (ok : permOK n p = true) : Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun i => ⟨at8 p i, of_decide_eq_true
    (Bool.and_eq_true_iff.mp (all_at ok i)).1⟩
  Equiv.ofBijective f <| (Fintype.bijective_iff_injective_and_card f).2 ⟨by
    intro i j h
    have inv (a : Fin n) : at8 (p >>> 24) (f a) = a.val :=
      eq_of_beq (Bool.and_eq_true_iff.mp (all_at ok a)).2
    exact Fin.ext ((inv i).symm.trans ((congrArg (fun x : Fin n => at8 (p >>> 24) x) h).trans
      (inv j))), rfl⟩

def packBits : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _+1, f => Nat.bit (f 0) (packBits fun i => f i.succ)

lemma packBits_at {n} (f : Fin n → Bool) (i : Fin n) :
    (packBits f).testBit i = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [packBits]
    | succ i => simp only [packBits, Fin.val_succ, Nat.testBit_bit_succ, ih]

lemma packBits_lt {n} (f : Fin n → Bool) : packBits f < 2^n := by
  induction n with
  | zero => simp [packBits]
  | succ n ih =>
    have := ih fun i => f i.succ
    rw [packBits, Nat.bit_val, pow_succ]
    cases h : f 0 <;> simp <;> omega

/-- All masks in a catalogue use 8-bit rows, including at smaller orders. -/
structure Catalogue where
  size : Nat
  graph : Nat → Nat

def Covers (n : Nat) (c : Catalogue) : Prop :=
  ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
    ∃ i : Fin c.size, ∃ e : Equiv.Perm (Fin n),
      ∀ a b, G.Adj (e a) (e b) ↔ adj (c.graph i) a b = true

def independent (n g s : Nat) := every n fun i =>
  !(s.testBit i) || (get 8 g i &&& s == 0)

def extend (g s : Nat) : Nat → Nat → Bool
  | 0, 0 => false
  | i+1, 0 => s.testBit i
  | 0, j+1 => s.testBit j
  | i+1, j+1 => adj g i j

def checkExt (n : Nat) (c d : Catalogue) (w : Nat → Nat → Nat) (i s : Nat) : Bool :=
  let g := c.graph i
  let p := w i s
  let j := p >>> 48
  !(independent n g s) || ((j < d.size) && permOK (n+1) p &&
    every (n+1) fun a => every (n+1) fun b =>
      extend g s (at8 p a) (at8 p b) == adj (d.graph j) a b)

lemma row_bit (g i : Nat) (j : Fin 8) : (get 8 g i).testBit j = adj g i j := by
  rw [get, Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [j.isLt]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change _ = decide ((g >>> (8*i+j.val)) % 2 = 1)
  rw [Nat.shiftRight_eq_div_pow]

theorem step {n : Nat} (hn : n ≤ 8) {c d : Catalogue} (hc : Covers n c)
    (w : Nat → Nat → Nat)
    (hw : ∀ i : Fin c.size, ∀ s : Fin (2^n), checkExt n c d w i s = true) :
    Covers (n+1) d := by
  intro G ht
  obtain ⟨i,e,he⟩ := hc (G.comap Fin.succ) (pullback_free _ ht)
  let f : Fin (n+1) → Fin (n+1) := Fin.cons 0 (fun j => (e j).succ)
  have hf : Function.Injective f := by
    intro a b
    cases a using Fin.cases <;> cases b using Fin.cases <;> simp [f]
    exact fun h => False.elim (Fin.succ_ne_zero _ h.symm)
  let v (a : Fin n) := decide (G.Adj 0 (e a).succ)
  let s := packBits v
  have ind : independent n (c.graph i) s = true := by
    apply List.all_eq_true.mpr
    intro a ha
    let x : Fin n := ⟨a,List.mem_range.mp ha⟩
    change (!(s.testBit x) || (get 8 (c.graph i) x &&& s == 0)) = true
    by_cases hx : G.Adj 0 (e x).succ
    · apply Bool.or_eq_true_iff.mpr
      right
      apply beq_iff_eq.mpr
      apply Nat.eq_of_testBit_eq
      intro b
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hb : b < n
      · let y : Fin n := ⟨b,hb⟩
        have hy : ¬ (adj (c.graph i) x y = true ∧ G.Adj 0 (e y).succ) := by
          rintro ⟨h,h'⟩
          have hxy : G.Adj (e x).succ (e y).succ := (he x y).mpr h
          exact G.isIndepSet_neighborSet_of_triangleFree ht 0 hx h' hxy.ne hxy
        rw [row_bit _ _ ⟨b,hb.trans_le hn⟩, show s.testBit b = v y from packBits_at v y]
        simpa [v, y] using hy
      · have hb' : s < 2^b := (packBits_lt v).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        have hbit := Nat.testBit_mod_two_pow (x := s) (j := b) (i := b)
        rw [Nat.mod_eq_of_lt hb'] at hbit
        simp at hbit
        simp [hbit]
    · simp [s, packBits_at, v, hx]
  have H := hw i ⟨s, packBits_lt v⟩
  simp only [checkExt, ind, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at H
  let t := toPerm H.1.2
  refine ⟨⟨_,H.1.1⟩,t.trans (Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf,rfl⟩)), ?_⟩
  have h (a b : Fin (n+1)) : G.Adj (f a) (f b) ↔ extend (c.graph i) s a b = true := by
    cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp [f, extend, s, packBits_at, v, ← he, G.adj_comm 0]
  intro a b
  exact (h (t a) (t b)).trans (iff_of_eq (congrArg (· = true)
    (eq_of_beq (all_at (all_at H.2 a) b))))

end Erdos128.Cert
