import Erdos128.Cert.Accum
import Erdos128.Cert.Tables
import Erdos128.Cert.Reps

open SimpleGraph Finset
namespace Erdos128.Cert
set_option maxHeartbeats 2000000

structure Four where
  zero : Nat → Block
  two : Nat → Block
  four : Nat → Block
  six : Nat → Block

def Four.t0 (C : Four) : Test 0 4 := ⟨sh0,C.zero⟩
def Four.t2 (C : Four) : Test 2 3 := ⟨sh2,C.two⟩
def Four.t4 (C : Four) : Test 4 2 := ⟨sh4,C.four⟩
def Four.t6 (C : Four) : Test 6 1 := ⟨sh6,C.six⟩
def Four.Valid (C : Four) := C.t0.ok = true ∧ C.t2.ok = true ∧ C.t4.ok = true ∧ C.t6.ok = true

noncomputable def Four.value (C : Four) (num den l h : Nat) (E : Board (Fin 8)) :=
  orbit C.t0 num den l h E + orbit C.t2 num den l h E + orbit C.t4 num den l h E + orbit C.t6 num den l h E

def Negative (C : Four) (num den l h i : Nat) : Prop :=
  C.value num den l h (board8 (cat8.graph i)) < 0

def inspect (C : Four) (num den l h : Nat) (v0 v2 v4 v6 : Stream) :=
  decide (576*estimate C.t0 num den l h v0 + 36*estimate C.t2 num den l h v2 +
    4*estimate C.t4 num den l h v4 + estimate C.t6 num den l h v6 < 0)

theorem negative {C : Four} (hc : C.Valid) {num den l h i : Nat}
    {v0 v2 v4 v6 : Stream}
    (a0 : ∃ w u, verify tl0 rt0 sh0 lanes0 (cat8.graph i) w u v0 = true)
    (a2 : ∃ w u, verify tl2 rt2 sh2 lanes2 (cat8.graph i) w u v2 = true)
    (a4 : ∃ w u, verify tl4 rt4 sh4 lanes4 (cat8.graph i) w u v4 = true)
    (a6 : ∃ w u, verify tl6 rt6 sh6 lanes6 (cat8.graph i) w u v6 = true)
    (hn : inspect C num den l h v0 v2 v4 v6 = true) : Negative C num den l h i := by
  obtain ⟨_, _, a0⟩ := a0
  obtain ⟨_, _, a2⟩ := a2
  obtain ⟨_, _, a4⟩ := a4
  obtain ⟨_, _, a6⟩ := a6
  have lt := of_decide_eq_true hn
  have aux {k r} (t : Test r k) (ht : t.ok = true) (v : Stream) (hm : MassOK v) :
      (scan (entry t num den l h) v : ℚ) ≤ (estimate t num den l h v : ℚ) := by
    exact_mod_cast estimate_ge ht num den l h v hm
  unfold Negative Four.value
  obtain ⟨e0,m0⟩ := replay order0 actions0 tile0 table0 (by decide) hc.1
    (show 0 < sh0.modulus ∧ sh0.modulus ≤ 4096 by decide) num den l h a0
  obtain ⟨e2,m2⟩ := replay order2 actions2 tile2 table2 (by decide) hc.2.1
    (show 0 < sh2.modulus ∧ sh2.modulus ≤ 4096 by decide) num den l h a2
  obtain ⟨e4,m4⟩ := replay order4 actions4 tile4 table4 (by decide) hc.2.2.1
    (show 0 < sh4.modulus ∧ sh4.modulus ≤ 4096 by decide) num den l h a4
  obtain ⟨e6,m6⟩ := replay order6 actions6 tile6 table6 (by decide) hc.2.2.2
    (show 0 < sh6.modulus ∧ sh6.modulus ≤ 4096 by decide) num den l h a6
  rw [e0,e2,e4,e6]
  have lt' := (Int.cast_lt (R:=ℚ)).mpr lt
  push_cast at lt'
  norm_num [Nat.factorial]
  linarith only [lt',aux _ hc.1 v0 m0,aux _ hc.2.1 v2 m2,
    aux _ hc.2.2.1 v4 m4,aux _ hc.2.2.2 v6 m6]

theorem finish {C : Four} (hc : C.Valid) {num den l h : Nat}
    (checked : ∀ i : Fin 410, Negative C num den l h i)
    (V : Type) [Fintype V] (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hlo : l * Fintype.card V ^ 2 ≤ 2000 * G.edgeSet.ncard)
    (hhi : 2000 * G.edgeSet.ncard ≤ h * Fintype.card V ^ 2) :
    Good G num den := by
  classical
  by_contra hb
  have H : Band G num den l h := ⟨by exact_mod_cast hlo, by exact_mod_cast hhi,fun e => hb e.good⟩
  have hv : Nonempty V := by
    by_contra! he
    exact H.bad ⟨fun _ => 0,by simp,by simp,by simp [cost,pairCost]⟩
  have low : 0 ≤ ∑ f : Fin 8 → V, C.value num den l h (pull (board G) f) := by
    simp only [Four.value,sum_add_distrib]
    exact add_nonneg (add_nonneg (add_nonneg (orbit_sum_nonneg G H _ hc.1)
      (orbit_sum_nonneg G H _ hc.2.1)) (orbit_sum_nonneg G H _ hc.2.2.1))
      (orbit_sum_nonneg G H _ hc.2.2.2)
  apply (not_lt_of_ge low)
  apply sum_neg
  · intro f _
    obtain ⟨i,p,eq⟩ := representative G cover8 ht f
    have h := checked ⟨i,i.isLt⟩
    change C.value num den l _ (board8 (cat8.graph i)) < 0 at h
    change pull (pull (board G) f) p = board8 (cat8.graph i) at eq
    rw [← eq] at h
    simpa only [Four.value,orbit_iso] using h
  · exact univ_nonempty

def Segment (p : Nat → Prop) (a b : Nat) := ∀ i, a ≤ i → i < b → p i

lemma single {p : Nat → Prop} {i : Nat} (h : p i) : Segment p i (i+1) := by
  intro j h1 h2
  rwa [show j = i by omega]

lemma join {p : Nat → Prop} {a b c : Nat} (h : Segment p a b) (g : Segment p b c) :
    Segment p a c := by
  intro j h1 h2
  rcases lt_or_ge j b with hj | hj
  · exact h j h1 hj
  · exact g j hj h2

end Erdos128.Cert
