import Erdos128.Cert9.Deletions
import Erdos128.Cert9.Extensions

namespace Erdos128.Cert9
open Cert SimpleGraph Finset Equiv
set_option maxHeartbeats 2500000

def check8 (C : Four) (num den l h : Nat) (v0 v2 v4 v6 : Stream) (z : Int) :=
  decide (576*estimate C.t0 num den l h v0 + 36*estimate C.t2 num den l h v2 +
    4*estimate C.t4 num den l h v4 + estimate C.t6 num den l h v6 ≤ z)

theorem upper8 {C : Four} (hc : C.Valid) {num den l h i : Nat}
    {v0 v2 v4 v6 : Stream}
    (a0 : ∃ w u, verify tl0 rt0 sh0 lanes0 (cat8.graph i) w u v0 = true)
    (a2 : ∃ w u, verify tl2 rt2 sh2 lanes2 (cat8.graph i) w u v2 = true)
    (a4 : ∃ w u, verify tl4 rt4 sh4 lanes4 (cat8.graph i) w u v4 = true)
    (a6 : ∃ w u, verify tl6 rt6 sh6 lanes6 (cat8.graph i) w u v6 = true)
    {z : Int} (hn : check8 C num den l h v0 v2 v4 v6 z = true) :
    C.value num den l h (board8 (cat8.graph i)) ≤ (z:ℚ) := by
  obtain ⟨_, _, a0⟩ := a0
  obtain ⟨_, _, a2⟩ := a2
  obtain ⟨_, _, a4⟩ := a4
  obtain ⟨_, _, a6⟩ := a6
  have lt := of_decide_eq_true hn
  have aux {k r} (t : Test r k) (ht : t.ok = true) (v : Stream) (hm : MassOK v) :
      (scan (entry t num den l h) v : ℚ) ≤ (estimate t num den l h v : ℚ) := by
    exact_mod_cast estimate_ge ht num den l h v hm
  unfold Four.value
  obtain ⟨e0,m0⟩ := replay order0 actions0 tile0 table0 (by decide) hc.1
    (show 0 < sh0.modulus ∧ sh0.modulus ≤ 4096 by decide) num den l h a0
  obtain ⟨e2,m2⟩ := replay order2 actions2 tile2 table2 (by decide) hc.2.1
    (show 0 < sh2.modulus ∧ sh2.modulus ≤ 4096 by decide) num den l h a2
  obtain ⟨e4,m4⟩ := replay order4 actions4 tile4 table4 (by decide) hc.2.2.1
    (show 0 < sh4.modulus ∧ sh4.modulus ≤ 4096 by decide) num den l h a4
  obtain ⟨e6,m6⟩ := replay order6 actions6 tile6 table6 (by decide) hc.2.2.2
    (show 0 < sh6.modulus ∧ sh6.modulus ≤ 4096 by decide) num den l h a6
  rw [e0,e2,e4,e6]
  have lt' := (Int.cast_le (R:=ℚ)).mpr lt
  push_cast at lt'
  norm_num [Nat.factorial]
  linarith only [lt',aux _ hc.1 v0 m0,aux _ hc.2.1 v2 m2,
    aux _ hc.2.2.1 v4 m4,aux _ hc.2.2.2 v6 m6]


def EvenOK (C : Four) (l h : Nat) (m : Nat → Int) :=
  Segment (fun i => C.value 1 43 l h (board8 (cat8.graph i)) ≤ (m i : ℚ)) 0 410

noncomputable def marginal (C : Four) (l h : Nat) (E : Board (Fin 9)) :=
  ∑ j : Fin 9, C.value 1 43 l h (erase E j)

def projected (m : Nat → Int) (i : Nat) :=
  ((List.range 9).map fun j => m (delIdx i j)).sum

theorem marginal_le {C : Four} {l h : Nat} {m : Nat → Int} (hm : EvenOK C l h m)
    (i : Fin 1897) :
    marginal C l h (board9 (graphs i)) ≤ (projected m i : ℚ) := by
  rw [marginal,projected,sum_range_list,Int.cast_sum]
  refine sum_le_sum fun j _ => ?_
  have hd := deleted i (Nat.zero_le _) i.isLt
  obtain ⟨hb,e,he⟩ := deletion_spec (j := j) (all_at hd j)
  have h' := hm (delIdx i j) (Nat.zero_le _) hb
  unfold delIdx at h' ⊢
  dsimp only at h'
  rw [← he] at h'
  simpa only [Four.value,orbit_iso] using h'

theorem marginal_iso (C : Four) (l h : Nat) (E : Board (Fin 9)) (p : Perm (Fin 9)) :
    marginal C l h (restrict E p) = marginal C l h E := by
  refine Fintype.sum_equiv p _ _ fun j => ?_
  obtain ⟨e,he⟩ := erase_iso E p j
  simp only [he,Four.value,orbit_iso]

/-- With replacement each deleted sample has exactly |V| extensions.
The nine deletions therefore have total weight 9|V|. -/
theorem marginal_sum {V : Type} [Fintype V] (G : SimpleGraph V) (C : Four) (l h : Nat) :
    (∑ f : Fin 9 → V, marginal C l h (restrict (board G) f)) =
      9 * (Fintype.card V : ℚ) * ∑ f : Fin 8 → V, C.value 1 43 l h (pull (board G) f) := by
  have eq (j : Fin 9) :
      (∑ f : Fin 9 → V, C.value 1 43 l h (erase (restrict (board G) f) j)) =
      (Fintype.card V : ℚ) * ∑ f : Fin 8 → V, C.value 1 43 l h (pull (board G) f) := by
    let e := (Fin.consEquiv (fun _ : Fin 9 => V)).trans
      ((swap (0:Fin 9) j).symm.arrowCongr (Equiv.refl V))
    rw [← e.sum_comp,Fintype.sum_prod_type]
    have aux (v : V) (f : Fin 8 → V) :
        erase (restrict (board G) (e (v,f))) j = pull (board G) f := by
      funext a b
      simp [erase,restrict,pull,e,arrowCongr,Fin.consEquiv]
    simp only [aux,sum_const,card_univ,nsmul_eq_mul]
  unfold marginal
  rw [sum_comm]
  simp only [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_assoc]

def Invariant (F : Board (Fin 9) → ℚ) :=
  ∀ E (p : Perm (Fin 9)), F (restrict E p) = F E

theorem finish9 {C : Four} {l h : Nat} {m : Nat → Int} (hc : C.Valid)
    (hm : EvenOK C l h m) (F : Board (Fin 9) → ℚ) (hf : Invariant F)
    (checked : Segment (fun i => F (board9 (graphs i)) + (projected m i : ℚ) < 0) 0 1897)
    (V : Type) [Fintype V] (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hlo : l * Fintype.card V ^ 2 ≤ 2000 * G.edgeSet.ncard)
    (hhi : 2000 * G.edgeSet.ncard ≤ h * Fintype.card V ^ 2)
    (pos : Band G 1 43 l h → 0 ≤ ∑ f : Fin 9 → V, F (restrict (board G) f)) :
    Good G 1 43 := by
  classical
  by_contra hb
  have H : Band G 1 43 l h := ⟨by exact_mod_cast hlo,by exact_mod_cast hhi,fun e => hb e.good⟩
  have hv : Nonempty V := by
    by_contra! he
    exact H.bad ⟨fun _ => 0,by simp,by simp,by simp [cost,pairCost]⟩
  have low : 0 ≤ ∑ f : Fin 8 → V, C.value 1 43 l h (pull (board G) f) := by
    simp only [Four.value,sum_add_distrib]
    exact add_nonneg (add_nonneg (add_nonneg (orbit_sum_nonneg G H _ hc.1)
      (orbit_sum_nonneg G H _ hc.2.1)) (orbit_sum_nonneg G H _ hc.2.2.1))
      (orbit_sum_nonneg G H _ hc.2.2.2)
  have nonneg : 0 ≤ ∑ f : Fin 9 → V, (F (restrict (board G) f) +
      marginal C l h (restrict (board G) f)) := by
    rw [sum_add_distrib,marginal_sum]
    exact add_nonneg (pos H) (mul_nonneg (by positivity) low)
  apply not_lt_of_ge nonneg
  refine sum_neg (fun f _ => ?_) univ_nonempty
  obtain ⟨i,p,hp⟩ := classify_comap9 (graphs := graphs)
    (fun i => grown i (Nat.zero_le _) i.isLt) G ht f
  rw [← hf _ p,← marginal_iso C l h _ p,hp]
  exact lt_of_le_of_lt (add_le_add le_rfl (marginal_le hm i)) (checked i (Nat.zero_le _) i.isLt)

end Erdos128.Cert9
