import Erdos128.Cert.Tiles

namespace Erdos128.Cert
open Equiv Finset
set_option maxHeartbeats 2000000
variable {r k : Nat}

/-- All root permutations in increasing order of the low 24 bits. -/
structure Roots (r : Nat) where
  word : Nat → Nat
  autos : Nat → List Nat

def Roots.ok (P : Roots r) := (r ≤ 8) && every r.factorial fun i =>
  permOK r (P.word i) &&
  ((i == 0) || (P.word (i-1) % 16777216 < P.word i % 16777216)) &&
  (P.word i % 16777216 == total r fun a => at8 (P.word i) a <<< (3*a))

noncomputable def Roots.order {P : Roots r} (ok : P.ok = true) (i : Fin r.factorial) :=
  toPerm (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (all_at (Bool.and_eq_true_iff.mp ok).2 i)).1).1

theorem Roots.complete {P : Roots r} (ok : P.ok = true) :
    Function.Bijective (Roots.order ok) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [Fintype.card_perm,Fintype.card_fin,Fintype.card_fin]⟩
  let f (i : Fin r.factorial) := P.word i % 16777216
  have hs : StrictMono f := by
    obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.factorial_pos r).ne'
    have lift : StrictMono (fun i : Fin (n+1) => f (Fin.cast h.symm i)) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      have t := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (all_at (Bool.and_eq_true_iff.mp ok).2 (Fin.cast h.symm i.succ))).1).2
      simpa [f] using t
    intro i j hij
    exact lift (a := Fin.cast h i) (b := Fin.cast h j) hij
  intro i j e
  apply hs.injective
  have eq (a : Fin r.factorial) : f a =
      ∑ x : Fin r, ((Roots.order ok a x).val <<< (3*x.val)) := by
    have H := eq_of_beq (Bool.and_eq_true_iff.mp (all_at (Bool.and_eq_true_iff.mp ok).2 a)).2
    rw [total_eq] at H
    exact H
  rw [eq,eq,e]

def imageMask (r g p : Nat) :=
  total r fun i => total r fun j =>
    (adj g (at8 p i) (at8 p j)).toNat <<< (8*i+j)

def Roots.active (P : Roots r) (s : Shape) (i : Nat) :=
  ((List.range r.factorial).map P.word).filter fun p =>
    let a := imageMask r (s.mask i) p
    a == s.mask (s.select a)

def Roots.check (P : Roots r) (s : Shape) (i : Nat) :=
  (P.active s i == P.autos i) && (P.autos i).all fun p =>
    s.select (imageMask r (s.mask i) p) == i

def acts (P : Roots r) (s : Shape) :=
  ∀ i : Fin s.count, P.check s i = true

/-- Evaluate on a canonical ordering of the root set. The block index and
the allowed permutations depend only on this small graph. -/
def Witness (g : Nat) (a : Fin r → Fin 8) (s : Shape) (i : Nat) :=
  ∀ x y, adj g (a x) (a y) = adj (s.mask i) (x : Fin r) (y : Fin r)

def cell (r k g : Nat) (s : Shape) (u x : Nat → Nat) :=
  (total k fun i => get 12 s.key ((total r fun j => (adj g (x i) (u j)).toNat <<< j)*k +
    total k fun j => (adj g (x i) (x j)).toNat)) % s.modulus

def bridge (k g : Nat) (x y : Nat → Nat) :=
  total k fun i => total k fun j => (adj g (x i) (y j)).toNat

def board8 (g : Nat) : Board (Fin 8) := fun a b => adj g a b


lemma cell_eq {u x : Nat → Nat} (g : Nat) (s : Shape) (a : Fin r → Fin 8) (b : Fin k → Fin 8)
    (hu : ∀ i, u (i : Fin r) = a i) (hx : ∀ i, x (i : Fin k) = b i) :
    cell r k g s u x = flag s (board8 g) a b := by
  simp only [cell,total_eq,hu,hx,flag,board8]

lemma bridge_eq {x y : Nat → Nat} (g : Nat) (a b : Fin k → Fin 8)
    (hx : ∀ i, x (i : Fin k) = a i) (hy : ∀ i, y (i : Fin k) = b i) :
    bridge k g x y = crossEdge (board8 g) a b := by
  simp only [bridge,total_eq,hx,hy,crossEdge,board8]

lemma sum_range_list (n : Nat) (f : Nat → ℤ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range,← List.sum_toFinset f List.nodup_range, List.toFinset_range]

theorem sum_roots {P : Roots r} (ok : P.ok = true) {T : Test r k}
    (actsOk : acts P T.shape) (num den l h g : Nat)
    (a : Fin r → Fin 8) (b c : Fin k → Fin 8)
    (u x y : Nat → Nat) (hu : ∀ i : Fin r, u i = a i)
    (hx : ∀ i : Fin k, x i = b i) (hy : ∀ i : Fin k, y i = c i)
    (i : Fin T.shape.count) (hW : Witness g a T.shape i) :
    (∑ z : Perm (Fin r), T.term num den l h (board8 g) (a ∘ z) b c) =
      ((P.autos i).map fun p => (T.blocks i).value num den l h (bridge k g x y)
        (cell r k g T.shape (u ∘ at8 p) x) (cell r k g T.shape (u ∘ at8 p) y)).sum := by
  let D (p : Nat) := imageMask r (T.shape.mask i) p
  let F (j p : Nat) := (T.blocks j).value num den l h (bridge k g x y)
    (cell r k g T.shape (u ∘ at8 p) x) (cell r k g T.shape (u ∘ at8 p) y)
  let funP (p : Nat) := if D p == T.shape.mask (T.shape.select (D p))
    then F (T.shape.select (D p)) p else 0
  have H (z : Fin r.factorial) :
      T.term num den l h (board8 g) (a ∘ Roots.order ok z) b c = funP (P.word z) := by
    have hd : stamp (board8 g) (a ∘ Roots.order ok z) = D (P.word z) := by
      unfold Witness at hW
      simp only [stamp, Function.comp_apply, board8, hW, D, imageMask, total_eq]
      rfl
    have he (j : Fin r) : (u ∘ at8 (P.word z)) j = (a (Roots.order ok z j)).val :=
      hu (Roots.order ok z j)
    unfold Test.term funP F
    rw [hd,cell_eq g _ _ _ he hx,cell_eq g _ _ _ he hy,bridge_eq g _ _ hx hy]
    rfl
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (Roots.complete ok))]
  change (∑ z, T.term num den l h (board8 g) (a ∘ Roots.order ok z) b c) = _
  simp only [H]
  rw [← sum_range_list r.factorial (fun j => funP (P.word j))]
  have HC := actsOk i
  simp only [Roots.check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at HC
  let L := (List.range r.factorial).map P.word
  have aux (l' : List Nat) : (l'.map funP).sum =
      ((l'.filter (fun p => D p == T.shape.mask (T.shape.select (D p)))).map
        fun p => F (T.shape.select (D p)) p).sum := by
    induction l' with
    | nil => rfl
    | cons p l' ih =>
      rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
      unfold funP
      split <;> simp
  have r1 : (L.map funP).sum = ((P.active T.shape i).map
      fun p => F (T.shape.select (D p)) p).sum := aux L
  rw [HC.1] at r1
  unfold L at r1
  rw [List.map_map] at r1
  refine r1.trans (congrArg List.sum (List.map_congr_left fun p hp => ?_))
  have := HC.2 p hp
  change T.shape.select (D p) = _ at this
  rw [this]

end Erdos128.Cert
