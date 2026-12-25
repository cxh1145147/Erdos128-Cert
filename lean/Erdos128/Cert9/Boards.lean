import Erdos128.Cert.Reps
import Erdos128.Cert.Digits

namespace Erdos128.Cert9
open Cert SimpleGraph Finset Equiv
open scoped Classical
set_option maxHeartbeats 2000000

def bit (g i j : Nat) := Nat.mod (Nat.shiftRight g (Nat.add (Nat.mul 9 i) j)) 2
def edge9 (g i j : Nat) := decide (bit g i j = 1)
def board9 (g : Nat) : Board (Fin 9) := fun i j => edge9 g i j
def restrict (E : Board A) (f : Fin 9 → A) : Board (Fin 9) := fun i j => E (f i) (f j)

def at9 (p i : Nat) := Nat.mod (Nat.mod (Nat.shiftRight p (Nat.mul 4 i)) 16) 9

def perm9OK (n p : Nat) := every n fun i =>
  (at9 p i < n) && (at9 (p >>> 36) (at9 p i) == i)

noncomputable def perm9 {n p : Nat} (ok : perm9OK n p = true) : Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun i => ⟨at9 p i, of_decide_eq_true
    (Bool.and_eq_true_iff.mp (all_at ok i)).1⟩
  Equiv.ofBijective f <| (Fintype.bijective_iff_injective_and_card f).2 ⟨by
    intro i j h
    have inv (a : Fin n) : at9 (p >>> 36) (f a) = a.val :=
      eq_of_beq (Bool.and_eq_true_iff.mp (all_at ok a)).2
    exact Fin.ext ((inv i).symm.trans ((congrArg (fun x : Fin n => at9 (p >>> 36) x) h).trans
      (inv j))), rfl⟩


/-- The front vertex is the new vertex. The other positions use cover8. -/
def extension (graphs : Nat → Nat) (i s w : Nat) : Bool :=
  let j := w >>> 72
  !(independent 8 (cat8.graph i) s) || ((j < 1897) && perm9OK 9 w &&
    every 9 fun a => every 9 fun b =>
      extend (cat8.graph i) s (at9 w a) (at9 w b) == edge9 (graphs j) a b)

theorem classify_comap9 {graphs : Nat → Nat}
    (hw : ∀ i : Fin 410, ∃ w : Nat, every 256 (fun s => extension graphs i s (get 84 w s)) = true)
    {V : Type} (G : SimpleGraph V) (ht : G.CliqueFree 3) (f₀ : Fin 9 → V) :
    ∃ j : Fin 1897, ∃ p : Perm (Fin 9), restrict (restrict (board G) f₀) p = board9 (graphs j) := by
  let H := G.comap f₀
  have hT := pullback_free f₀ ht
  have hn : 8 ≤ 8 := le_rfl
  obtain ⟨i,e,he⟩ := cover8 (H.comap Fin.succ) (pullback_free _ hT)
  let f : Fin 9 → Fin 9 := Fin.cons 0 (fun j => (e j).succ)
  have hf : Function.Injective f := by
    intro a b
    cases a using Fin.cases <;> cases b using Fin.cases <;> simp [f]
    exact fun h => False.elim (Fin.succ_ne_zero _ h.symm)
  let v (a : Fin 8) := decide (H.Adj 0 (e a).succ)
  let s := packBits v
  have ind : independent 8 (cat8.graph i) s = true := by
    apply List.all_eq_true.mpr
    intro a ha
    let x : Fin 8 := ⟨a,List.mem_range.mp ha⟩
    change (!(s.testBit x) || (get 8 (cat8.graph i) x &&& s == 0)) = true
    by_cases hx : H.Adj 0 (e x).succ
    · apply Bool.or_eq_true_iff.mpr
      right
      apply beq_iff_eq.mpr
      apply Nat.eq_of_testBit_eq
      intro b
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hb : b < 8
      · let y : Fin 8 := ⟨b,hb⟩
        have hy : ¬ (adj (cat8.graph i) x y = true ∧ H.Adj 0 (e y).succ) := by
          rintro ⟨h,h'⟩
          have hxy : H.Adj (e x).succ (e y).succ := (he x y).mpr h
          exact H.isIndepSet_neighborSet_of_triangleFree hT 0 hx h' hxy.ne hxy
        rw [row_bit _ _ ⟨b,hb.trans_le hn⟩, show s.testBit b = v y from packBits_at v y]
        simpa [v, y] using hy
      · have hb' : s < 2^b := (packBits_lt v).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        have hbit := Nat.testBit_mod_two_pow (x := s) (j := b) (i := b)
        rw [Nat.mod_eq_of_lt hb'] at hbit
        simp at hbit
        simp [hbit]
    · simp [s, packBits_at, v, hx]
  obtain ⟨w,hw'⟩ := hw i
  have hX := all_at hw' ⟨s, packBits_lt v⟩
  simp only [extension, ind, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at hX
  let t := perm9 hX.1.2
  refine ⟨⟨_,hX.1.1⟩,t.trans (Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf,rfl⟩)), ?_⟩
  have h (a b : Fin 9) : H.Adj (f a) (f b) ↔ extend (cat8.graph i) s a b = true := by
    cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp [f, extend, s, packBits_at, v, ← he, H.adj_comm 0]
  funext a b
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans ((h (t a) (t b)).trans
    (iff_of_eq (congrArg (· = true) (eq_of_beq (all_at (all_at hX.2 a) b))))))

def deletion (g j w : Nat) :=
  (w >>> 72 < 410) && perm9OK 9 w && (at9 w 0 == j) &&
    every 8 fun a => every 8 fun b =>
      edge9 g (at9 w (a+1)) (at9 w (b+1)) == adj (cat8.graph (w >>> 72)) a b

def erase (E : Board (Fin 9)) (j : Fin 9) := pull E (fun i => swap 0 j i.succ)

lemma erase_iso (E : Board (Fin 9)) (p : Perm (Fin 9)) (j : Fin 9) :
    ∃ e : Perm (Fin 8), erase (restrict E p) j = pull (erase E (p j)) e := by
  let t := ((swap 0 j).trans p).trans (swap 0 (p j))
  have hz : t 0 = 0 := by simp [t]
  have hn (a : Fin 8) : t a.succ ≠ 0 := fun h => a.succ_ne_zero (t.injective (h.trans hz.symm))
  let u (a : Fin 8) := (t a.succ).pred (hn a)
  have hu (a : Fin 8) : (u a).succ = t a.succ := Fin.succ_pred _ _
  have inj : Function.Injective u := by
    intro a b h
    exact Fin.succ_injective _ (t.injective (by rw [← hu,← hu,h]))
  let e := Equiv.ofBijective u ((Fintype.bijective_iff_injective_and_card u).2 ⟨inj,rfl⟩)
  have hh (a : Fin 8) : swap 0 (p j) (e a).succ = p (swap 0 j a.succ) := by
    change swap 0 (p j) (u a).succ = _
    rw [hu]
    simp [t]
  exact ⟨e,by funext a b; simp only [erase,pull,restrict,hh]⟩

lemma deletion_spec {g w : Nat} {j : Fin 9} (h : deletion g j w = true) :
    w >>> 72 < 410 ∧ ∃ e : Perm (Fin 8),
      pull (erase (board9 g) j) e = board8 (cat8.graph (w >>> 72)) := by
  simp only [deletion,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  let p := perm9 h.1.1.2
  have hp : p 0 = j := Fin.ext h.1.2
  obtain ⟨e, he⟩ := erase_iso (board9 g) p 0
  rw [hp] at he
  refine ⟨h.1.1.1,e,?_⟩
  rw [← he]
  funext a b
  simp only [erase,pull,swap_self,refl_apply]
  exact eq_of_beq (all_at (all_at h.2 a) b)

end Erdos128.Cert9
