import Erdos128.Cert.Read

namespace Erdos128.Cert
open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
variable {r k : Nat}

lemma valid_of_fast (t : Tiles r k) (P : Roots r) (s : Shape) (g W : Nat)
    (hr : r ≤ 8) (h : validFast t P s g W = true) : validOrder t P s g W = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have H := all_at h ⟨j,List.mem_range.mp hj⟩
  simp only [force_eq,Bool.and_eq_true] at H
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr H.1,List.all_eq_true.mpr fun a ha =>
    List.all_eq_true.mpr fun b hb => ?_⟩
  let p := t.word j
  let w := get 16 W j
  let u := normalize P s p w
  let v : Fin 8 := ⟨u a,Nat.mod_lt _ (by decide)⟩
  have e : get 8 (gather r g 1 u) v = get 8 (s.mask (w >>> 10)) a :=
    eq_of_beq (all_at H.2 ⟨_,List.mem_range.mp ha⟩)
  have hB := List.mem_range.mp hb
  have hbit := mask_at g u v hr ⟨b,hB⟩
  rw [e] at hbit
  have hh := congrArg (fun n : Nat => n.testBit 0) hbit
  simp only [get_bit _ _ _ _ (show 0 < 1 by decide),one_mul,Nat.add_zero,
    Nat.testBit_bool_toNat,decide_true,Bool.true_and] at hh
  have H' := row_bit (s.mask (w >>> 10)) a ⟨b,hB.trans_le hr⟩
  apply beq_iff_eq.mpr
  simpa using hh.symm.trans H'

def pairAt (P : Roots r) (T : Test r k) (num den l h g p w a : Nat) :=
  let u := normalize (P := P) T.shape p w ∘ at8 a
  let x := left r p
  let y := right r k p
  let X := cell r k g T.shape u x
  let Y := cell r k g T.shape u y
  let B := T.blocks (w >>> 10)
  B.value num den l h (bridge k g x y) X Y + B.value num den l h (bridge k g y x) Y X

lemma run_pair (P : Roots r) (T : Test r k) (num den l h g p w : Nat) :
    run P T num den l h g p w = ∑ a : Fin (P.autos (w >>> 10)).length,
      pairAt P T num den l h g p w ((P.autos (w >>> 10)).get a) := by
  rw [run,half,half,← List.sum_map_add,← Fin.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map (P.autos _) (pairAt P T num den l h g p w)).symm

def place (P : Roots r) (s : Shape) (A : Lanes) (V : Stream) (k g p w H j : Nat) :=
  places P s A V k g p w H (fun loc => loc j)

lemma location_hit (s : Shape) (V : Stream) (i e f X Y H j : Nat)
    (hit : location s V i e f X Y H j < V.size) :
    get 32 V.words (location s V i e f X Y H j) =
      ordered i e f (get 16 X j % s.modulus) (get 16 Y j % s.modulus) := by
  simp only [location,force_eq,bucket,Nat.beq_eq] at hit ⊢
  split at hit
  · rename_i h
    simp only [h,ite_true]
    exact h
  · exact (Nat.lt_irrefl _ hit).elim

lemma place_hit (P : Roots r) (T : Test r k) (ok : T.ok = true)
    (hm : 0 < T.shape.modulus ∧ T.shape.modulus ≤ 4096)
    (hr : r ≤ 8) (hk : k ≤ 4) {A : Lanes} (ht : LaneSpec P T.shape k A)
    (num den l h g p w H : Nat) (V : Stream) (hl : every 8 (fun v => !(adj g v v)) = true)
    (hi : w >>> 10 < T.shape.count) (b : Fin (P.autos (w >>> 10)).length)
    (hit : place P T.shape A V k g p w H b < V.size) :
    entry T num den l h (get 32 V.words (place P T.shape A V k g p w H b)) =
      pairAt P T num den l h g p w ((P.autos (w >>> 10)).get b) := by
  let i : Fin T.shape.count := ⟨_,hi⟩
  let e := if k == 1 then bitN g (at8 p r) (at8 p (r+k)) else 0
  let f := if k == 1 then bitN g (at8 p (r+k)) (at8 p r) else 0
  let x := left r p
  let y := right r k p
  let u := normalize P T.shape p w
  let L := lanes k g (gather r g 1 u) (A i)
  have he : e < 2 := by unfold e; split; exact Nat.mod_lt _ (by decide); decide
  have hf : f < 2 := by unfold f; split; exact Nat.mod_lt _ (by decide); decide
  have B : (T.blocks i).ok k = true := all_at (Bool.and_eq_true_iff.mp ok).2 i
  have hxy (a d : Nat) : (T.blocks i).value num den l h e a d =
      (T.blocks i).value num den l h (bridge k g x y) a d ∧
      (T.blocks i).value num den l h f a d = (T.blocks i).value num den l h (bridge k g y x) a d := by
    by_cases hc : k = 1
    · have bit (x y) : bridge k g x y = bitN g (x 0) (y 0) := by
        rw [hc]
        simp only [bridge,total,Nat.zero_add]
        change (decide (bitN g (x 0) (y 0) = 1)).toNat = _
        have : bitN g (x 0) (y 0) < 2 := Nat.mod_lt _ (by decide)
        by_cases h1 : bitN g (x 0) (y 0) = 1
        · simp [h1]
        · simp [h1]; omega
      rw [bit,bit]
      simp only [e,f,hc,beq_self_eq_true,ite_true,x,y,left,right,Nat.add_zero]
      trivial
    · simp [Block.ignore B hc]
  change entry T num den l h (get 32 V.words (location T.shape V i e f (L x) (L y) H b)) = _
  rw [location_hit T.shape V i e f (L x) (L y) H b hit,
      entry_ordered _ ok num den _ _ _ _ _ _ _ hi he hf
        ((Nat.mod_lt _ hm.1).trans_le hm.2) ((Nat.mod_lt _ hm.1).trans_le hm.2)]
  unfold L
  rw [lanes_spec ht hr hk g hl u x (fun _ => Nat.mod_lt _ (by decide)) i b,
      lanes_spec ht hr hk g hl u y (fun _ => Nat.mod_lt _ (by decide)) i b]
  exact congrArg₂ (· + ·) (hxy _ _).1 (hxy _ _).2

theorem replay {P : Roots r} (ok : P.ok = true) {T : Test r k}
    (ha : acts P T.shape) {t : Tiles r k} (ht : t.valid = true)
    {A : Lanes} (table : LaneSpec P T.shape k A)
    (hcard : t.size*r.factorial < 65535) (hb : T.ok = true)
    (hm : 0 < T.shape.modulus ∧ T.shape.modulus ≤ 4096)
    (num den l h : Nat) {g W H : Nat} {V : Stream}
    (hw : verify t P T.shape A g W H V = true) :
    orbit T num den l h (board8 g) = (k.factorial:ℚ)^2 * scan (entry T num den l h) V ∧ MassOK V := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hw
  obtain ⟨⟨⟨hl,hv⟩,hs⟩,he⟩ := hw
  have size := (Tiles.count ht).1
  have hr : r ≤ 8 := by omega
  have hk : k ≤ 4 := by omega
  have hd := valid_of_fast t P T.shape g W hr hv
  let w (z : Fin t.size) := get 16 W z
  let U (z : Fin t.size) := P.autos (w z >>> 10)
  let I := Σ z : Fin t.size, Fin (U z).length
  let hint (z : Fin t.size) := H >>> (get 20 H z)
  let loc (a : I) := place P T.shape A V k g (t.word a.1) (w a.1) (hint a.1) a.2
  let F (a : I) := pairAt P T num den l h g (t.word a.1) (w a.1) ((U a.1).get a.2)
  have hi (z : Fin t.size) : w z >>> 10 < T.shape.count := by
    have h' := all_at hd z
    simp only [goodOrder,Bool.and_eq_true,decide_eq_true_eq] at h'
    exact h'.1.2
  have card : Fintype.card I < 65535 := by
    unfold I
    rw [Fintype.card_sigma]
    apply lt_of_le_of_lt _ hcard
    have bound : ∑ _z : Fin t.size, r.factorial = t.size*r.factorial := by simp
    rw [← bound]
    apply sum_le_sum
    intro z _
    have e := eq_of_beq (Bool.and_eq_true_iff.mp (ha ⟨_,hi z⟩)).1
    rw [Fintype.card_fin]
    unfold U
    rw [← e]
    exact List.length_filter_le _ _ |>.trans (by simp [fact_eq])
  have eq : ∑ a : I, 1 <<< (16*loc a) = V.counts := by
    rw [← he,Fintype.sum_sigma]
    simp only [tally,places,force_eq,total_eq]
    rfl
  refine ⟨?_,counted_mass V loc card hs eq⟩
  have sum := counted V loc (entry T num den l h) (by omega) hs eq F
    (fun a => place_hit P T hb hm hr hk table num den l h g _ _ _ V hl (hi a.1) a.2)
  rw [score_eq ok ha ht num den l h g W hd,sum,Fintype.sum_sigma,score,sum_range_list]
  simp only [run_pair]
  rfl

end Erdos128.Cert
