import Erdos128.Cert.Values
import Mathlib.Algebra.BigOperators.Fin

open Finset SimpleGraph Equiv
open scoped Classical
namespace Erdos128.Cert
set_option maxHeartbeats 2000000

abbrev Pos (r k : Nat) := Fin r ⊕ Fin k ⊕ Fin k
abbrev Board (A : Type) := A → A → Bool
abbrev Labels (r k : Nat) := Pos r k ≃ Fin 8
variable {r k : Nat} {A V : Type}

def R (u : Pos r k → A) (i : Fin r) := u (.inl i)
def X (u : Pos r k → A) (i : Fin k) := u (.inr (.inl i))
def Y (u : Pos r k → A) (i : Fin k) := u (.inr (.inr i))

def combine (u : Fin r → A) (x y : Fin k → A) : Pos r k → A :=
  Sum.elim u (Sum.elim x y)

def unpack : (Pos r k → A) ≃ (Fin r → A) × (Fin k → A) × (Fin k → A) where
  toFun f := (R f, X f, Y f)
  invFun t := combine t.1 t.2.1 t.2.2
  left_inv f := by funext a; rcases a with i|i|i <;> rfl
  right_inv _ := rfl

/-- The key of a free tuple is a sum of vertex contributions. Collisions
would just identify two flags. No completeness assumption on the keys. -/
structure Shape where
  count : Nat
  codes : Nat
  key : Nat
  modulus : Nat
  table : Nat
  denom : Nat

def Shape.mask (s : Shape) (i : Nat) := get 64 s.codes i
def Shape.select (s : Shape) (a : Nat) := get 8 s.table (a % s.denom) % s.count

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

lemma total_eq (n) (f : Nat → Nat) : total n f = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

def stamp (E : Board A) (u : Fin r → A) : Nat :=
  ∑ i, ∑ j : Fin r, (E (u i) (u j)).toNat <<< (8*i.val+j.val)

def flag (s : Shape) (E : Board A) (u : Fin r → A) (x : Fin k → A) : Nat :=
  (∑ i, get 12 s.key ((∑ j : Fin r, (E (x i) (u j)).toNat <<< j.val) * k +
    ∑ j : Fin k, (E (x i) (x j)).toNat)) % s.modulus

def crossEdge (E : Board A) (x y : Fin k → A) : Nat :=
  ∑ i, ∑ j, (E (x i) (y j)).toNat

lemma flag_perm (s : Shape) (E : Board A) (u : Fin r → A) (x : Fin k → A)
    (p : Perm (Fin k)) : flag s E u (x ∘ p) = flag s E u x := by
  unfold flag
  congr 1
  apply Fintype.sum_equiv p
  intro i
  dsimp only [Function.comp_apply]
  rw [show (∑ j, (E (x (p i)) (x (p j))).toNat) =
    ∑ j, (E (x (p i)) (x j)).toNat from Equiv.sum_comp p (fun j => (E (x (p i)) (x j)).toNat)]

lemma cross_perm (E : Board A) (x y : Fin k → A) (a b : Perm (Fin k)) :
    crossEdge E (x ∘ a) (y ∘ b) = crossEdge E x y := by
  unfold crossEdge
  exact Fintype.sum_equiv a _ _ fun _ => Fintype.sum_equiv b _ _ fun _ => rfl

structure Test (r k : Nat) where
  shape : Shape
  blocks : Nat → Block

def Test.ok (t : Test r k) := (0 < t.shape.count) &&
  every t.shape.count (fun i => (t.blocks i).ok k)

def Test.term (t : Test r k) (num den l h : Nat) (E : Board A) (u : Fin r → A)
    (x y : Fin k → A) : Int :=
  let a := stamp E u
  let i := t.shape.select a
  if a == t.shape.mask i then
    (t.blocks i).value num den l h (crossEdge E x y) (flag t.shape E u x) (flag t.shape E u y)
  else 0

noncomputable def board (G : SimpleGraph V) : Board V := fun x y => decide (G.Adj x y)

variable {num den l h : Nat} [Fintype V] (G : SimpleGraph V)

lemma term_nonneg (H : Band G num den l h) (t : Test r k) (ok : t.ok = true) :
    0 ≤ ∑ u : Pos r k → V, (t.term num den l h (board G) (R u) (X u) (Y u) : ℚ) := by
  rw [← (unpack (A:=V) (r:=r) (k:=k)).symm.sum_comp, Fintype.sum_prod_type]
  apply sum_nonneg
  intro u _
  rw [Fintype.sum_prod_type]
  change 0 ≤ ∑ x, ∑ y, (t.term num den l h (board G) u x y : ℚ)
  let a := stamp (board G) u
  let i := t.shape.select a
  by_cases ha : a = t.shape.mask i
  · have hi : i < t.shape.count := Nat.mod_lt _ (of_decide_eq_true
      (Bool.and_eq_true_iff.mp ok).1)
    simp only [Test.term, show (stamp (board G) u == t.shape.mask
      (t.shape.select (stamp (board G) u))) = true from beq_iff_eq.mpr ha, ite_true]
    exact value_sum G H (t.blocks i) (all_at (Bool.and_eq_true_iff.mp ok).2 ⟨i,hi⟩)
      (flag t.shape (board G) u) (crossEdge (board G)) (by
        rintro rfl x y; simp [crossEdge,board,edge])
  · simp [Test.term, show ¬ stamp (board G) u = t.shape.mask
      (t.shape.select (stamp (board G) u)) from ha]

noncomputable def orbit (t : Test r k) (num den l h : Nat) (E : Board (Fin 8)) : ℚ :=
  ∑ p : Labels r k, (t.term num den l h E (R p) (X p) (Y p) : ℚ)

def pull (E : Board A) (f : Fin 8 → A) : Board (Fin 8) := fun i j => E (f i) (f j)

lemma orbit_iso (t : Test r k) (num den l h : Nat) (E : Board (Fin 8)) (e : Perm (Fin 8)) :
    orbit t num den l h (pull E e) = orbit t num den l h E :=
  Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl _) e) _ _ fun _ => rfl

theorem sampling (t : Test r k) (num den l h : Nat) :
    (∑ f : Fin 8 → V, orbit t num den l h (pull (board G) f)) =
      Fintype.card (Labels r k) *
        ∑ u : Pos r k → V, (t.term num den l h (board G) (R u) (X u) (Y u) : ℚ) := by
  unfold orbit
  rw [sum_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_congr rfl fun p _ => ?_
  exact Fintype.sum_equiv (p.symm.arrowCongr (Equiv.refl V)) _ _ fun _ => rfl

lemma orbit_sum_nonneg (H : Band G num den l h) (t : Test r k) (ok : t.ok = true) :
    0 ≤ ∑ f : Fin 8 → V, orbit t num den l h (pull (board G) f) := by
  rw [sampling]
  exact mul_nonneg (by positivity) (term_nonneg G H t ok)

omit [Fintype V] in
theorem representative {c : Catalogue} (cov : Covers 8 c) (ht : G.CliqueFree 3)
    (f : Fin 8 → V) : ∃ i : Fin c.size, ∃ p : Perm (Fin 8),
      pull (pull (board G) f) p = fun (a b : Fin 8) => adj (c.graph i) a b := by
  obtain ⟨i,e,h⟩ := cov _ (pullback_free f ht)
  refine ⟨i,e,?_⟩
  funext a b
  exact Bool.eq_iff_iff.mpr ((decide_eq_true_iff).trans (h a b))

end Erdos128.Cert
