import Erdos128.Cert9.Boards
namespace Erdos128.Cert9
open Cert Equiv SimpleGraph Finset
set_option maxHeartbeats 2000000

variable {r k m : Nat} {A V : Type}
abbrev Labels9 (r k : Nat) := Pos r k ≃ Fin 9

structure Trial (r k : Nat) where
  shape : Shape
  val : Nat → Nat → Nat → Nat → Int
  sym : ∀ i e a b, val i e a b = val i e b a

def Trial.term (t : Trial r k) (E : Board A) (u : Fin r → A) (x y : Fin k → A) : Int :=
  let a := stamp E u
  let i := t.shape.select a
  if a == t.shape.mask i then
    t.val i (if k == 1 then crossEdge E x y else 0) (flag t.shape E u x) (flag t.shape E u y)
  else 0

noncomputable def orbit9 (t : Trial r k) (E : Board (Fin 9)) : ℚ :=
  ∑ p : Labels9 r k, (t.term E (R p) (X p) (Y p) : ℚ)

lemma orbit9_iso (t : Trial r k) (E : Board (Fin 9)) (e : Perm (Fin 9)) :
    orbit9 t (restrict E e) = orbit9 t E :=
  Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl _) e) _ _ fun _ => rfl

theorem sampling9 [Fintype V] (G : SimpleGraph V) (t : Trial r k) :
    (∑ f : Fin 9 → V, orbit9 t (restrict (board G) f)) =
      Fintype.card (Labels9 r k) *
        ∑ u : Pos r k → V, (t.term (board G) (R u) (X u) (Y u) : ℚ) := by
  unfold orbit9
  rw [sum_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_congr rfl fun p _ => ?_
  exact Fintype.sum_equiv (p.symm.arrowCongr (Equiv.refl V)) _ _ fun _ => rfl

/-- A transversal for permutations of the roots, permutations within each
half, and interchange of the halves. The witness order on the roots can
be changed separately for each host. -/
structure Tiles9 (r k : Nat) where
  size : Nat
  word : Nat → Nat

def line_9 (p : Nat) (i : Nat) : Fin 9 := ⟨at9 p i, Nat.mod_lt _ (by decide)⟩

def tag_9 (k p a : Nat) := total k fun i => 1 <<< at9 p (a+i)
def sortKey_9 (r k p : Nat) := 512 * tag_9 k p r + tag_9 k p (r+k)

def Tiles9.valid (t : Tiles9 r k) : Bool :=
  (r+k+k == 9) && (t.size * r.factorial * 2 * k.factorial * k.factorial == 362880) &&
  every t.size fun i =>
    let p := t.word i
    perm9OK 9 p && (tag_9 k p r < tag_9 k p (r+k)) &&
      ((i == 0) || (sortKey_9 r k (t.word (i-1)) < sortKey_9 r k p))

lemma Tiles9.info {t : Tiles9 r k} (ok : t.valid = true) (i : Fin t.size) :
    perm9OK 9 (t.word i) = true ∧ tag_9 k (t.word i) r < tag_9 k (t.word i) (r+k) ∧
      (i.val = 0 ∨ sortKey_9 r k (t.word (i.val-1)) < sortKey_9 r k (t.word i)) := by
  have := all_at (Bool.and_eq_true_iff.mp ok).2 i
  simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,and_assoc] using this

lemma Tiles9.count {t : Tiles9 r k} (ok : t.valid = true) :
    r+k+k = 9 ∧ t.size * r.factorial * 2 * k.factorial * k.factorial = 362880 := by
  simpa only [Bool.and_eq_true, beq_iff_eq] using (Bool.and_eq_true_iff.mp ok).1

lemma Tiles9.unique {t : Tiles9 r k} (ok : t.valid = true) :
    Function.Injective (fun i : Fin t.size => sortKey_9 r k (t.word i)) := by
  apply StrictMono.injective
  have step (i : Nat) (h : i+1 < t.size) :
      sortKey_9 r k (t.word i) < sortKey_9 r k (t.word (i+1)) := by
    simpa using (Tiles9.info ok ⟨i+1,h⟩).2.2
  intro i j h
  change sortKey_9 r k (t.word i.val) < sortKey_9 r k (t.word j.val)
  have aux (a b : Nat) (ha : a < b) (hb : b < t.size) :
      sortKey_9 r k (t.word a) < sortKey_9 r k (t.word b) := by
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases e : a = b
      · exact e ▸ step b hb
      exact (ih (by omega) (by omega)).trans (step b hb)
  exact aux _ _ h j.isLt

def slot9 (h : r+k+k = 9) (x : Pos r k) : Fin 9 :=
  ⟨slot r k x, by rcases x with i|i|i <;> simp [slot] <;> omega⟩

lemma pos_card_9 (h : r+k+k = 9) : Fintype.card (Pos r k) = 9 := by
  simp [Pos,← add_assoc,h]

noncomputable def seat_9 (h : r+k+k = 9) : Labels9 r k :=
  Equiv.ofBijective (slot9 h) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro a b e
    have := congrArg Fin.val e
    rcases a with i|i|i <;> rcases b with j|j|j <;>
      simp [slot9,slot] at this ⊢ <;> omega, by rw [pos_card_9 h,Fintype.card_fin]⟩)

noncomputable def Tiles9.label {t : Tiles9 r k} (ok : t.valid = true)
    (i : Fin t.size) : Labels9 r k :=
  (seat_9 (Tiles9.count ok).1).trans (perm9 (Tiles9.info ok i).1)

def arrange_9 (a : Labels9 r k) (u : Perm (Fin r)) (b : Bool)
    (p q : Perm (Fin k)) : Labels9 r k :=
  (sumCongr u (orient b p q)).trans a


noncomputable def deal_9 {t : Tiles9 r k} (ok : t.valid = true) (s : Picks r k t.size) :=
  arrange_9 (Tiles9.label ok s.1) s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2

def weight_9 (f : Fin k → Fin 9) := ∑ i, 1 <<< (f i).val

lemma weight_tag_9 (p a : Nat) (q : Perm (Fin k)) :
    weight_9 (fun i => line_9 p (a+(q i).val)) = tag_9 k p a := by
  rw [weight_9,tag_9,total_eq]
  exact Fintype.sum_equiv q _ _ fun _ => rfl

lemma tags_9 {t : Tiles9 r k} (ok : t.valid = true) (i : Fin t.size)
    (u : Perm (Fin r)) (b : Bool) (p q : Perm (Fin k)) :
    let d := deal_9 ok (i,u,b,p,q)
    weight_9 (X d) = (if b then tag_9 k (t.word i) (r+k) else tag_9 k (t.word i) r) ∧
    weight_9 (Y d) = (if b then tag_9 k (t.word i) r else tag_9 k (t.word i) (r+k)) := by
  cases b
  · exact ⟨weight_tag_9 (t.word i) r p, weight_tag_9 (t.word i) (r+k) q⟩
  · exact ⟨weight_tag_9 (t.word i) (r+k) p, weight_tag_9 (t.word i) r q⟩

theorem deals_9 {t : Tiles9 r k} (ok : t.valid = true) : Function.Bijective (deal_9 ok) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨i,u,b,p,q⟩ ⟨j,v,c,z,w⟩ h
    have h1 := congrArg (fun a : Labels9 r k => weight_9 (X a)) h
    have h2 := congrArg (fun a : Labels9 r k => weight_9 (Y a)) h
    rw [(tags_9 ok i u b p q).1, (tags_9 ok j v c z w).1] at h1
    rw [(tags_9 ok i u b p q).2, (tags_9 ok j v c z w).2] at h2
    have hi := (Tiles9.info ok i).2.1
    have hj := (Tiles9.info ok j).2.1
    have e : b = c := by cases b <;> cases c <;> simp_all only [ite_true, Bool.false_eq_true, ite_false] <;> omega
    subst c
    have ij : i = j := Tiles9.unique ok (by
      dsimp only [sortKey_9]
      cases b <;> simp at h1 h2 <;> rw [h1,h2])
    subst j
    have hr : u = v := by
      apply Equiv.ext
      intro x
      have e : Sum.inl (u x) = (Sum.inl (v x) : Pos r k) :=
        (Tiles9.label ok i).injective (Equiv.ext_iff.mp h (.inl x))
      exact Sum.inl.inj e
    have hp : p = z ∧ q = w := by
      have f (x : Fin k ⊕ Fin k) : orient b p q x = orient b z w x :=
        Sum.inr.inj ((Tiles9.label ok i).injective (Equiv.ext_iff.mp h (.inr x)))
      cases b
      · exact ⟨Equiv.ext fun x => Sum.inl.inj (f (.inl x)),
          Equiv.ext fun x => Sum.inr.inj (f (.inr x))⟩
      · exact ⟨Equiv.ext fun x => Sum.inr.inj (f (.inl x)),
          Equiv.ext fun x => Sum.inl.inj (f (.inr x))⟩
    rw [hr,hp.1,hp.2]
  · have hc := Tiles9.count ok
    unfold Picks Labels9
    rw [Fintype.card_equiv (seat_9 hc.1),pos_card_9 hc.1]
    simp only [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,Fintype.card_bool,← mul_assoc]
    exact hc.2

theorem tile_sum_9 {t : Tiles9 r k} (ok : t.valid = true) (T : Trial r k)
    (E : Board (Fin 9)) :
    orbit9 T E = (k.factorial:ℚ)^2 *
      ∑ i : Fin t.size, ∑ u : Perm (Fin r),
        let a := Tiles9.label ok i
        ((T.term E (R a ∘ u) (X a) (Y a) + T.term E (R a ∘ u) (Y a) (X a) : ℤ) : ℚ) := by
  unfold orbit9
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (deals_9 ok))]
  simp only [Picks,Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_
  let a := Tiles9.label ok i
  have H (x y : Fin k → Fin 9) (p q : Perm (Fin k)) :
      T.term E (R a ∘ u) (x ∘ p) (y ∘ q) = T.term E (R a ∘ u) x y := by
    simp only [Trial.term,flag_perm,cross_perm]
  rw [Fintype.sum_bool]
  change (∑ p, ∑ q, (T.term E (R a ∘ u) (Y a ∘ (p : Perm (Fin k)))
    (X a ∘ (q : Perm (Fin k))) : ℚ)) +
    (∑ p, ∑ q, (T.term E (R a ∘ u) (X a ∘ (p : Perm (Fin k)))
    (Y a ∘ (q : Perm (Fin k))) : ℚ)) = _
  simp only [H,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,Int.cast_add]
  unfold a
  ring

end Erdos128.Cert9
