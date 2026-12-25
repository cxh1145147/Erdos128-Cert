import Erdos128.Cert.Sampling

namespace Erdos128.Cert
open Equiv Finset
set_option maxHeartbeats 2000000

variable {r k m : Nat}

/-- A transversal for permutations of the roots, permutations within each
half, and interchange of the halves. The witness order on the roots can
be changed separately for each host. -/
structure Tiles (r k : Nat) where
  size : Nat
  word : Nat → Nat

def slot (r k : Nat) : Pos r k → Nat :=
  Sum.elim Fin.val (Sum.elim (fun i => r+i.val) (fun i => r+k+i.val))

def line (p : Nat) (i : Nat) : Fin 8 := ⟨at8 p i, Nat.mod_lt _ (by decide)⟩

def tag (k p a : Nat) := total k fun i => 1 <<< at8 p (a+i)
def sortKey (r k p : Nat) := 256 * tag k p r + tag k p (r+k)

def Tiles.valid (t : Tiles r k) : Bool :=
  (r+k+k == 8) && (t.size * r.factorial * 2 * k.factorial * k.factorial == 40320) &&
  every t.size fun i =>
    let p := t.word i
    permOK 8 p && (tag k p r < tag k p (r+k)) &&
      ((i == 0) || (sortKey r k (t.word (i-1)) < sortKey r k p))

lemma Tiles.info {t : Tiles r k} (ok : t.valid = true) (i : Fin t.size) :
    permOK 8 (t.word i) = true ∧ tag k (t.word i) r < tag k (t.word i) (r+k) ∧
      (i.val = 0 ∨ sortKey r k (t.word (i.val-1)) < sortKey r k (t.word i)) := by
  have := all_at (Bool.and_eq_true_iff.mp ok).2 i
  simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,and_assoc] using this

lemma Tiles.count {t : Tiles r k} (ok : t.valid = true) :
    r+k+k = 8 ∧ t.size * r.factorial * 2 * k.factorial * k.factorial = 40320 := by
  simpa only [Bool.and_eq_true, beq_iff_eq] using (Bool.and_eq_true_iff.mp ok).1

lemma Tiles.unique {t : Tiles r k} (ok : t.valid = true) :
    Function.Injective (fun i : Fin t.size => sortKey r k (t.word i)) := by
  apply StrictMono.injective
  have step (i : Nat) (h : i+1 < t.size) :
      sortKey r k (t.word i) < sortKey r k (t.word (i+1)) := by
    simpa using (Tiles.info ok ⟨i+1,h⟩).2.2
  intro i j h
  change sortKey r k (t.word i.val) < sortKey r k (t.word j.val)
  have aux (a b : Nat) (ha : a < b) (hb : b < t.size) :
      sortKey r k (t.word a) < sortKey r k (t.word b) := by
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases e : a = b
      · exact e ▸ step b hb
      exact (ih (by omega) (by omega)).trans (step b hb)
  exact aux _ _ h j.isLt

def slot8 (h : r+k+k = 8) (x : Pos r k) : Fin 8 :=
  ⟨slot r k x, by rcases x with i|i|i <;> simp [slot] <;> omega⟩

lemma pos_card (h : r+k+k = 8) : Fintype.card (Pos r k) = 8 := by
  simp [Pos,← add_assoc,h]

noncomputable def seat (h : r+k+k = 8) : Labels r k :=
  Equiv.ofBijective (slot8 h) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro a b e
    have := congrArg Fin.val e
    rcases a with i|i|i <;> rcases b with j|j|j <;>
      simp [slot8,slot] at this ⊢ <;> omega, by rw [pos_card h,Fintype.card_fin]⟩)

noncomputable def Tiles.label {t : Tiles r k} (ok : t.valid = true)
    (i : Fin t.size) : Labels r k :=
  (seat (Tiles.count ok).1).trans (toPerm (Tiles.info ok i).1)

def orient (b : Bool) (p q : Perm (Fin k)) : Perm (Fin k ⊕ Fin k) :=
  if b then (sumCongr p q).trans (sumComm _ _) else sumCongr p q

def arrange (a : Labels r k) (u : Perm (Fin r)) (b : Bool)
    (p q : Perm (Fin k)) : Labels r k :=
  (sumCongr u (orient b p q)).trans a

abbrev Picks (r k m : Nat) := Fin m × Perm (Fin r) × Bool × Perm (Fin k) × Perm (Fin k)

noncomputable def deal {t : Tiles r k} (ok : t.valid = true) (s : Picks r k t.size) :=
  arrange (Tiles.label ok s.1) s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2

def weight (f : Fin k → Fin 8) := ∑ i, 1 <<< (f i).val

lemma weight_tag (p a : Nat) (q : Perm (Fin k)) :
    weight (fun i => line p (a+(q i).val)) = tag k p a := by
  rw [weight,tag,total_eq]
  exact Fintype.sum_equiv q _ _ fun _ => rfl

lemma tags {t : Tiles r k} (ok : t.valid = true) (i : Fin t.size)
    (u : Perm (Fin r)) (b : Bool) (p q : Perm (Fin k)) :
    let d := deal ok (i,u,b,p,q)
    weight (X d) = (if b then tag k (t.word i) (r+k) else tag k (t.word i) r) ∧
    weight (Y d) = (if b then tag k (t.word i) r else tag k (t.word i) (r+k)) := by
  cases b
  · exact ⟨weight_tag (t.word i) r p, weight_tag (t.word i) (r+k) q⟩
  · exact ⟨weight_tag (t.word i) (r+k) p, weight_tag (t.word i) r q⟩

theorem deals {t : Tiles r k} (ok : t.valid = true) : Function.Bijective (deal ok) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨i,u,b,p,q⟩ ⟨j,v,c,z,w⟩ h
    have h1 := congrArg (fun a : Labels r k => weight (X a)) h
    have h2 := congrArg (fun a : Labels r k => weight (Y a)) h
    rw [(tags ok i u b p q).1, (tags ok j v c z w).1] at h1
    rw [(tags ok i u b p q).2, (tags ok j v c z w).2] at h2
    have hi := (Tiles.info ok i).2.1
    have hj := (Tiles.info ok j).2.1
    have e : b = c := by cases b <;> cases c <;> simp_all only [ite_true, Bool.false_eq_true, ite_false] <;> omega
    subst c
    have ij : i = j := Tiles.unique ok (by
      dsimp only [sortKey]
      cases b <;> simp at h1 h2 <;> rw [h1,h2])
    subst j
    have hr : u = v := by
      apply Equiv.ext
      intro x
      have e : Sum.inl (u x) = (Sum.inl (v x) : Pos r k) :=
        (Tiles.label ok i).injective (Equiv.ext_iff.mp h (.inl x))
      exact Sum.inl.inj e
    have hp : p = z ∧ q = w := by
      have f (x : Fin k ⊕ Fin k) : orient b p q x = orient b z w x :=
        Sum.inr.inj ((Tiles.label ok i).injective (Equiv.ext_iff.mp h (.inr x)))
      cases b
      · exact ⟨Equiv.ext fun x => Sum.inl.inj (f (.inl x)),
          Equiv.ext fun x => Sum.inr.inj (f (.inr x))⟩
      · exact ⟨Equiv.ext fun x => Sum.inr.inj (f (.inl x)),
          Equiv.ext fun x => Sum.inl.inj (f (.inr x))⟩
    rw [hr,hp.1,hp.2]
  · have hc := Tiles.count ok
    unfold Picks Labels
    rw [Fintype.card_equiv (seat hc.1),pos_card hc.1]
    simp only [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,Fintype.card_bool,← mul_assoc]
    exact hc.2

theorem tile_sum {t : Tiles r k} (ok : t.valid = true) (T : Test r k)
    (num den l h : Nat) (E : Board (Fin 8)) :
    orbit T num den l h E = (k.factorial:ℚ)^2 *
      ∑ i : Fin t.size, ∑ u : Perm (Fin r),
        let a := Tiles.label ok i
        ((T.term num den l h E (R a ∘ u) (X a) (Y a) + T.term num den l h E (R a ∘ u) (Y a) (X a) : ℤ) : ℚ) := by
  unfold orbit
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (deals ok))]
  simp only [Picks,Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_
  let a := Tiles.label ok i
  have H (x y : Fin k → Fin 8) (p q : Perm (Fin k)) :
      T.term num den l h E (R a ∘ u) (x ∘ p) (y ∘ q) = T.term num den l h E (R a ∘ u) x y := by
    simp only [Test.term,flag_perm,cross_perm]
  rw [Fintype.sum_bool]
  change (∑ p, ∑ q, (T.term num den l h E (R a ∘ u) (Y a ∘ (p : Perm (Fin k)))
    (X a ∘ (q : Perm (Fin k))) : ℚ)) +
    (∑ p, ∑ q, (T.term num den l h E (R a ∘ u) (X a ∘ (p : Perm (Fin k)))
    (Y a ∘ (q : Perm (Fin k))) : ℚ)) = _
  simp only [H,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,Int.cast_add]
  unfold a
  ring

end Erdos128.Cert
