import Erdos128.Cert9.Trace

namespace Erdos128.Cert9
open Cert Finset Equiv
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable {r k : Nat}

def Witness9 (g : Nat) (a : Fin r → Fin 9) (s : Shape) (i : Nat) :=
  ∀ x y, edge9 g (a x) (a y) = adj (s.mask i) (x : Fin r) (y : Fin r)

lemma cell9_eq {u x : Nat → Nat} (g : Nat) (s : Shape) (a : Fin r → Fin 9) (b : Fin k → Fin 9)
    (hu : ∀ i, u (i : Fin r) = a i) (hx : ∀ i, x (i : Fin k) = b i) :
    cell9 r k g s u x = flag s (board9 g) a b := by
  simp only [cell9,total_eq,hu,hx,flag,board9]

theorem sumRoots {P : Roots r} (ok : P.ok = true) {T : Trial r k}
    (actsOk : acts P T.shape) (g : Nat)
    (a : Fin r → Fin 9) (b c : Fin k → Fin 9)
    (u x y : Nat → Nat) (hu : ∀ i : Fin r, u i = a i)
    (hx : ∀ i : Fin k, x i = b i) (hy : ∀ i : Fin k, y i = c i)
    (e : Nat) (he' : (if k == 1 then crossEdge (board9 g) b c else 0) = e)
    (i : Fin T.shape.count) (hW : Witness9 g a T.shape i) :
    (∑ z : Perm (Fin r), T.term (board9 g) (a ∘ z) b c) =
      ((P.autos i).map fun p => T.val i e
        (cell9 r k g T.shape (u ∘ at8 p) x) (cell9 r k g T.shape (u ∘ at8 p) y)).sum := by
  let D (p : Nat) := imageMask r (T.shape.mask i) p
  let F (j p : Nat) := T.val j e
    (cell9 r k g T.shape (u ∘ at8 p) x) (cell9 r k g T.shape (u ∘ at8 p) y)
  let funP (p : Nat) := if D p == T.shape.mask (T.shape.select (D p))
    then F (T.shape.select (D p)) p else 0
  have H (z : Fin r.factorial) :
      T.term (board9 g) (a ∘ Roots.order ok z) b c = funP (P.word z) := by
    have hd : stamp (board9 g) (a ∘ Roots.order ok z) = D (P.word z) := by
      unfold Witness9 at hW
      simp only [stamp, Function.comp_apply, board9, hW, D, imageMask, total_eq]
      rfl
    have he (j : Fin r) : (u ∘ at8 (P.word z)) j = (a (Roots.order ok z j)).val :=
      hu (Roots.order ok z j)
    unfold Trial.term funP F
    rw [hd,cell9_eq g _ _ _ he hx,cell9_eq g _ _ _ he hy,he']
    rfl
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (Roots.complete ok))]
  change (∑ z, T.term (board9 g) (a ∘ Roots.order ok z) b c) = _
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


lemma link_eq {x y : Nat → Nat} (g : Nat) (a b : Fin k → Fin 9)
    (hx : ∀ i, x (i : Fin k) = a i) (hy : ∀ i, y (i : Fin k) = b i) :
    (if k == 1 then crossEdge (board9 g) a b else 0) = linkAt k g (x 0) (y 0) := by
  by_cases h : k = 1
  · subst k
    simp only [linkAt,crossEdge,board9,beq_self_eq_true,ite_true,Fin.sum_univ_one,
      ← hx,← hy,Fin.val_zero,edge9]
    have hb : bit g (x 0) (y 0) < 2 := Nat.mod_lt _ (by decide)
    by_cases he : bit g (x 0) (y 0) = 1
    · simp [he]
    · simp [he]; omega
  · simp [linkAt,h]

def entry9 (P : Roots r) (T : Trial r k) (D : Dict) (c : Nat) :=
  let i := root c
  let X := D.vec i (fstKey c)
  let Y := D.vec i (sndKey c)
  ∑ b : Fin (P.autos i).length, T.val i (link c)
    (get 16 X b % T.shape.modulus) (get 16 Y b % T.shape.modulus)

lemma witnessOfRows (g : Nat) (s : Shape) (i : Nat) (u : Nat → Nat)
    (a : Fin r → Fin 9) (hu : ∀ j : Fin r, u j = a j) (hr : r ≤ 8)
    (h : every r (fun j => Nat.beq (byte9 (gather_9 r g 1 u) (u j)) (byte (s.mask i) j)) = true) :
    Witness9 g a s i := by
  intro x y
  have he : get 9 (gather_9 r g 1 u) (a x) = get 8 (s.mask i) x := by
    rw [← hu]
    exact Nat.beq_eq.mp (all_at h x)
  have e := mask_at_9 g u (a x) (by omega : r ≤ 9) y
  rw [he,hu y] at e
  have eq := congrArg (fun n : Nat => n.testBit 0) e
  simp only [get_bit _ _ _ _ (show 0 < 1 by decide),one_mul,Nat.add_zero,
    Nat.testBit_bool_toNat,decide_true,Bool.true_and] at eq
  exact eq.symm.trans (row_bit _ _ ⟨y.val,y.isLt.trans_le hr⟩)

lemma tile_hit {P : Roots r} (ok : P.ok = true) {T : Trial r k}
    (ha : acts P T.shape) {t : Tiles9 r k} (ht : t.valid = true)
    {A : Lanes} (table : LaneSpec P T.shape k A) (hr : r ≤ 8) (hk : k ≤ 4)
    (D : Dict) (g : Nat) (hl : every 9 (fun v => !(edge9 g v v)) = true)
    (j : Fin t.size) (w c : Nat) (hw : w < r.factorial)
    (h : accepts T.shape A D r k g (t.word j) (P.word w) c = true) :
    let a := Tiles9.label ht j
    2 * entry9 P T D c = ∑ z : Perm (Fin r),
      (T.term (board9 g) (R a ∘ z) (X a) (Y a) + T.term (board9 g) (R a ∘ z) (Y a) (X a)) := by
  let a := Tiles9.label ht j
  let d := Roots.order ok ⟨w,hw⟩
  let p := t.word j
  let u := normRoot p (P.word w)
  let x := side r p
  let y := side (r+k) p
  let i := root c
  have hu (s : Fin r) : u s = ((R a ∘ d) s).val := rfl
  have hx (s : Fin k) : x s = (X a s).val := rfl
  have hy (s : Fin k) : y s = (Y a s).val := rfl
  simp only [accepts,force_eq,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨hi,he⟩,h1⟩,h2⟩,hm⟩ := h
  let I : Fin T.shape.count := ⟨i,hi⟩
  have hwit := witnessOfRows g T.shape i u _ hu hr he
  have s1 := sumRoots ok ha g _ _ _ u x y hu hx hy _ ((link_eq g _ _ hx hy).trans h1) I hwit
  have s2 := sumRoots ok ha g _ _ _ u y x hu hy hx _ ((link_eq g _ _ hy hx).trans h2) I hwit
  let M := gather_9 r g 1 u
  have key (z : Nat → Nat) (hz : ∀ j : Fin k, z j < 9) (b : Fin (P.autos i).length) :
      cell9 r k g T.shape (u ∘ at8 ((P.autos i).get b)) z =
        get 16 (lanes_9 k g M (A i) z) b % T.shape.modulus :=
    (lanes_spec_9 table (by omega) hk g hl u z hz I b).symm
  have H : 2 * entry9 P T D c = ∑ z : Perm (Fin r),
      (T.term (board9 g) ((R a ∘ d) ∘ z) (X a) (Y a) +
       T.term (board9 g) ((R a ∘ d) ∘ z) (Y a) (X a)) := by
    rw [sum_add_distrib,s1,s2,← List.sum_map_add]
    simp only [entry9,mul_sum,← List.ofFn_getElem_eq_map,Fin.sum_ofFn]
    refine sum_congr rfl fun b _ => ?_
    erw [key x (fun j => (hx j).symm ▸ (X a j).isLt) b,key y (fun j => (hy j).symm ▸ (Y a j).isLt) b]
    simp only [matchPair,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq] at hm
    change (lanes_9 k g M (A i) x = D.vec i (fstKey c) ∧ lanes_9 k g M (A i) y = D.vec i (sndKey c)) ∨
      (lanes_9 k g M (A i) x = D.vec i (sndKey c) ∧ lanes_9 k g M (A i) y = D.vec i (fstKey c)) at hm
    rcases hm with ⟨hX,hY⟩|⟨hX,hY⟩ <;> rw [hX,hY,two_mul] <;>
      first | exact congrArg₂ (· + ·) rfl (T.sym _ _ _ _) | exact congrArg₂ (· + ·) (T.sym _ _ _ _) rfl
  refine H.trans (Fintype.sum_equiv (Equiv.mulLeft d) _ _ fun z => ?_)
  rfl

lemma mass_of_replay {t : Tiles9 r k} {P : Roots r} {s : Shape} {A : Lanes}
    {D : Dict} {g : Nat} {v : Stream9} (hc : t.size < 16777216)
    (hv : ∃ w u, verify9 t P s A D g w u v = true) :
    total v.size (fun j => get 24 v.counts j) = t.size := by
  obtain ⟨_, _, h⟩ := hv
  exact verifiedMass hc h

theorem replay9 {P : Roots r} (ok : P.ok = true) {T : Trial r k}
    (ha : acts P T.shape) {t : Tiles9 r k} (ht : t.valid = true)
    {A : Lanes} (table : LaneSpec P T.shape k A) (hr : r ≤ 8) (hk : k ≤ 4)
    (hc : t.size < 16777216) {D : Dict} {g : Nat} {v : Stream9}
    (hv : ∃ w u, verify9 t P T.shape A D g w u v = true) :
    orbit9 T (board9 g) = (k.factorial:ℚ)^2 *
      (2 * scan9 (fun a => entry9 P T D (D.code (a % D.size))) v) := by
  obtain ⟨w,u,hw⟩ := hv
  simp only [verify9,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,total_eq] at hw
  obtain ⟨⟨hl,hs⟩,he⟩ := hw
  let loc (j : Fin t.size) := locate t P T.shape A D g w u v j
  let f (a : Nat) := 2 * entry9 P T D (D.code (a % D.size))
  let F (j : Fin t.size) :=
    let a := Tiles9.label ht j
    ∑ z : Perm (Fin r), (T.term (board9 g) (R a ∘ z) (X a) (Y a) +
      T.term (board9 g) (R a ∘ z) (Y a) (X a))
  have hit (j) (h : loc j < v.size) : f (get 24 v.words (loc j)) = F j := by
    simp only [loc,locate,force_eq] at h ⊢
    split at h
    · rename_i h'
      simp only [h',ite_true]
      exact tile_hit ok ha ht table hr hk D g hl j _ _ (of_decide_eq_true (Bool.and_eq_true_iff.mp h').1)
        (Bool.and_eq_true_iff.mp h').2
    · exact (lt_irrefl _ h).elim
  have eq := counted9 v loc f (by simpa using hc) hs he F hit
  have twice : scan9 f v = 2 * scan9 (fun a => entry9 P T D (D.code (a % D.size))) v := by
    simp only [scan9,mul_sum,f]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [tile_sum_9 ht]
  have hh := congrArg (fun a : Int => (a:ℚ)) (twice.symm.trans eq)
  simp only [F,Int.cast_mul,Int.cast_ofNat,Int.cast_sum] at hh
  rw [hh]

end Erdos128.Cert9
