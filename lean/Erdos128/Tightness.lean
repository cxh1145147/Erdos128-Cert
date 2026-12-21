import Erdos128.Basic

open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace Erdos128

/-! Exact minima. Counts on the five parts of a cycle are allowed to be unequal. -/

def LeastAt {W : Type} (G : SimpleGraph W) (s e : ℕ) : Prop :=
  (∃ S : Set W, S.ncard = s ∧ (G.induce S).edgeSet.ncard = e) ∧
  ∀ S : Set W, s ≤ S.ncard → e ≤ (G.induce S).edgeSet.ncard

private lemma realize {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (a : V → ℕ) (ha : ∀ v, a v ≤ k) :
    ∃ S : Set (V × Fin k), S.ncard = ∑ v, a v ∧
      (((blowup G k).induce S).edgeSet.ncard : ℚ) = cost G (fun v => a v) := by
  have h v : ∃ F : Finset (Fin k), #F = a v := by
    obtain ⟨F, _, hF⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k)))
      (n := a v) (by simpa using ha v)
    exact ⟨F,hF⟩
  choose F hF using h
  let S := univ.filter fun x : V × Fin k => x.2 ∈ F x.1
  have hf : fiberMass (mark S) = fun v => (a v : ℚ) := by
    funext v
    simp [fiberMass, S, mark, hF]
  refine ⟨↑S, ?_, ?_⟩
  · rw [Set.ncard_coe_finset]
    have hh := mass_mark S
    rw [Fintype.sum_prod_type] at hh
    change ∑ v, fiberMass (mark S) v = _ at hh
    simp only [hf, ← Nat.cast_sum] at hh
    exact_mod_cast hh.symm
  · rw [← edges_eq, ← cost_mark, blowup_cost, hf]

private lemma sum5 (f : ZMod 5 → ℚ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [show (univ : Finset (ZMod 5)) = {0,1,2,3,4} by decide]
  simp (config := { decide := true })
  ring

def cycle5 : SimpleGraph (ZMod 5) where
  Adj i j := i + 1 = j ∨ j + 1 = i
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

theorem cycle5_free : cycle5.CliqueFree 3 := by
  intro s hs
  obtain ⟨a,b,c,hab,hac,hbc,_⟩ := is3Clique_iff.mp hs
  have h : ∀ a b c : ZMod 5, (a + 1 = b ∨ b + 1 = a) →
      (a + 1 = c ∨ c + 1 = a) → ¬(b + 1 = c ∨ c + 1 = b) := by decide
  exact h a b c hab hac hbc

lemma blowupC5_eq (k : ℕ) : blowupC5 k = blowup cycle5 k := by
  ext x y
  rw [blowupC5, fromRel_adj]
  change (x ≠ y ∧ (cycle5.Adj x.1 y.1 ∨ cycle5.Adj y.1 x.1)) ↔ cycle5.Adj x.1 y.1
  exact ⟨fun h => h.2.elim id Adj.symm, fun h => ⟨fun e => h.ne (congrArg Prod.fst e), .inl h⟩⟩

theorem blowupC5_free (k : ℕ) : (blowupC5 k).CliqueFree 3 := by
  rw [blowupC5_eq]
  exact blowup_free _ _ cycle5_free

private lemma arc_c5 (i j : ZMod 5) :
    arc cycle5 i j = if i + 1 = j ∨ j + 1 = i then 1 else 0 := by
  by_cases h : i + 1 = j ∨ j + 1 = i
  · have h' : cycle5.Adj i j := h
    simp [arc, h', h]
  · have h' : ¬cycle5.Adj i j := h
    simp [arc, h', h]

lemma cycle5_cost (x : ZMod 5 → ℚ) :
    cost cycle5 x = x 0*x 1 + x 1*x 2 + x 2*x 3 + x 3*x 4 + x 4*x 0 := by
  simp (config := {decide := true}) [cost, pairCost, sum5, arc_c5]
  ring

/-- Split at the sign of the coefficient of the last coordinate.
The two endpoint bounds are sums of products of nonnegative factors. -/
lemma cycle5_lower (x : ZMod 5 → ℚ) (k : ℚ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ k) :
    k * (∑ i, x i - 2*k) ≤ cost cycle5 x := by
  rw [cycle5_cost, sum5]
  rcases le_total k (x 0 + x 3) with h|h
  · linarith only [mul_nonneg (sub_nonneg.mpr (hx 0).2) (sub_nonneg.mpr (hx 1).2),
      mul_nonneg (sub_nonneg.mpr (hx 2).2) (sub_nonneg.mpr (hx 3).2),
      mul_nonneg (hx 1).1 (hx 2).1, mul_nonneg (hx 4).1 (sub_nonneg.mpr h)]
  · linarith only [mul_nonneg (sub_nonneg.mpr (hx 1).2) (sub_nonneg.mpr (hx 2).2),
      mul_nonneg (hx 0).1 (hx 1).1, mul_nonneg (hx 2).1 (hx 3).1,
      mul_nonneg (sub_nonneg.mpr (hx 4).2) (sub_nonneg.mpr h)]

/-- Includes odd part sizes and the empty graph. -/
theorem blowupC5_exact (k : ℕ) : LeastAt (blowupC5 k) (5*k/2) (k*(k/2)) := by
  rw [blowupC5_eq]
  constructor
  · let a (v : ZMod 5) := if v = 0 ∨ v = 2 then k else if v = 3 then k/2 else 0
    obtain ⟨S, hs, he⟩ := realize cycle5 k a (by intro v; unfold a; split_ifs <;> omega)
    refine ⟨S, hs.trans ?_, ?_⟩
    · have h := sum5 (fun v => (a v : ℚ))
      simp (config := {decide := true}) only [← Nat.cast_sum, show a 0 = k by simp [a],
        show a 1 = 0 by simp (config := {decide := true}) [a],
        show a 2 = k by simp [a], show a 3 = k/2 by simp (config := {decide := true}) [a],
        show a 4 = 0 by simp (config := {decide := true}) [a]] at h
      have : (∑ v, a v) = k+0+k+k/2+0 := by exact_mod_cast h
      omega
    · rw [cycle5_cost] at he
      simp (config := {decide := true}) [a] at he
      exact_mod_cast he
  · intro S hs
    let x := fiberMass (mark S.toFinset)
    have hx (v : ZMod 5) : 0 ≤ x v ∧ x v ≤ k := by
      refine ⟨sum_nonneg fun _ _ => (mark_box _ _).1, ?_⟩
      simpa [x, fiberMass] using sum_le_sum (s := (univ : Finset (Fin k)))
        (fun i _ => (mark_box S.toFinset (v,i)).2)
    have hm : ∑ v, x v = (S.ncard : ℚ) := by
      unfold x fiberMass
      rw [← Fintype.sum_prod_type (mark S.toFinset), mass_mark, Set.toFinset_card,
        Set.fintypeCard_eq_ncard]
    have h := cycle5_lower x k hx
    rw [hm, show cost cycle5 x = _ from (blowup_cost cycle5 (mark S.toFinset)).symm,
      cost_mark, edges_eq, Set.coe_toFinset] at h
    have h' : ((k / 2 : ℕ) : ℚ) + 2 * k ≤ S.ncard := by
      exact_mod_cast (show k / 2 + 2*k ≤ S.ncard by omega)
    exact_mod_cast (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr h') (Nat.cast_nonneg k)).trans h

/-! Petersen graph in the usual two pentagons presentation, with the second
pentagon traversed in steps of two. -/

private def pRel (v w : Bool × ZMod 5) : Prop :=
  if v.1 = w.1 then
    (v.2 + (if v.1 then 2 else 1) = w.2 ∨ w.2 + (if v.1 then 2 else 1) = v.2)
  else v.2 = w.2

private instance pDec : DecidableRel pRel := fun v w => by unfold pRel; infer_instance

def petersenGraph : SimpleGraph (Bool × ZMod 5) where
  Adj := pRel
  symm := ⟨by
    intro i j h
    unfold pRel at *
    by_cases he : i.1 = j.1
    · simp only [he, ↓reduceIte] at *
      exact h.symm
    · simpa [Ne.symm he] using (show i.2 = j.2 from by simpa [he] using h).symm⟩
  loopless := ⟨by decide⟩

def blowupPetersen (k : ℕ) := blowup petersenGraph k

set_option maxHeartbeats 1000000 in
theorem petersenGraph_free : petersenGraph.CliqueFree 3 := by
  intro s hs
  obtain ⟨a,b,c,hab,hac,hbc,_⟩ := is3Clique_iff.mp hs
  have h : ∀ a b c, pRel a b → pRel a c → ¬pRel b c := by decide +kernel
  exact h a b c hab hac hbc

theorem blowupPetersen_free (k : ℕ) : (blowupPetersen k).CliqueFree 3 :=
  blowup_free _ _ petersenGraph_free

private lemma arc_p (v w : Bool × ZMod 5) :
    arc petersenGraph v w = if pRel v w then 1 else 0 := by
  by_cases h : pRel v w
  · have h' : petersenGraph.Adj v w := h
    simp [arc, h', h]
  · have h' : ¬petersenGraph.Adj v w := h
    simp [arc, h', h]

private lemma sumP (x : Bool × ZMod 5 → ℚ) :
    ∑ i, x i = (x (false, 0)) + (x (false, 1)) + (x (false, 2)) + (x (false, 3)) + (x (false, 4)) +
      (x (true, 0)) + (x (true, 1)) + (x (true, 2)) + (x (true, 3)) + (x (true, 4)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, sum5, sum5]
  ring

set_option maxHeartbeats 1200000 in
lemma petersen_cost (x : Bool × ZMod 5 → ℚ) :
    cost petersenGraph x =
      (x (false, 0))*(x (false, 1)) + (x (false, 1))*(x (false, 2)) + (x (false, 2))*(x (false, 3)) +
      (x (false, 3))*(x (false, 4)) + (x (false, 4))*(x (false, 0)) + (x (true, 0))*(x (true, 2)) +
      (x (true, 2))*(x (true, 4)) + (x (true, 4))*(x (true, 1)) + (x (true, 1))*(x (true, 3)) +
      (x (true, 3))*(x (true, 0)) + (x (false, 0))*(x (true, 0)) + (x (false, 1))*(x (true, 1)) +
      (x (false, 2))*(x (true, 2)) + (x (false, 3))*(x (true, 3)) + (x (false, 4))*(x (true, 4)) := by
  simp (config := {decide := true}) [cost, pairCost, sumP, arc_p]
  ring

/- Exhaust the ten membership bits in the kernel. Only the 252 vectors of
weight five require an edge test. -/
set_option maxHeartbeats 1600000 in
private lemma petersen_bits :
    ∀ a b c d e f g h i j : Bool,
      a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat + h.toNat + i.toNat + j.toNat = 5 →
      2 ≤ a.toNat*b.toNat + b.toNat*c.toNat + c.toNat*d.toNat + d.toNat*e.toNat +
        e.toNat*a.toNat + f.toNat*h.toNat + h.toNat*j.toNat + j.toNat*g.toNat +
        g.toNat*i.toNat + i.toNat*f.toNat + a.toNat*f.toNat + b.toNat*g.toNat +
        c.toNat*h.toNat + d.toNat*i.toNat + e.toNat*j.toNat := by
  decide +kernel

theorem petersen_five (S : Set (Bool × ZMod 5)) (hs : S.ncard = 5) :
    2 ≤ (petersenGraph.induce S).edgeSet.ncard := by
  let bit (v : Bool × ZMod 5) := decide (v ∈ S)
  have h (v) : mark S.toFinset v = ((bit v).toNat : ℚ) := by
    by_cases hv : v ∈ S <;> simp [mark, bit, hv]
  have hm := mass_mark S.toFinset
  rw [Set.toFinset_card, Set.fintypeCard_eq_ncard, hs, sumP] at hm
  simp only [h] at hm
  have he := petersen_bits (bit (false, 0)) (bit (false, 1)) (bit (false, 2)) (bit (false, 3)) (bit (false, 4))
    (bit (true, 0)) (bit (true, 1)) (bit (true, 2)) (bit (true, 3)) (bit (true, 4)) (by exact_mod_cast hm)
  suffices (2 : ℚ) ≤ cost petersenGraph (mark S.toFinset) by
    rw [cost_mark, edges_eq, Set.coe_toFinset] at this
    exact_mod_cast this
  rw [petersen_cost]
  simp only [h]
  exact_mod_cast he

theorem blowupPetersen_exact (k : ℕ) :
    LeastAt (blowupPetersen k) (5*k) (2*k^2) := by
  constructor
  · let a (v : Bool × ZMod 5) :=
      if v.1 = true ↔ v.2 = 1 ∨ v.2 = 3 then k else 0
    obtain ⟨S, hs, he⟩ := realize petersenGraph k a (by intro v; unfold a; split <;> omega)
    refine ⟨S, hs.trans ?_, ?_⟩
    · have h : (∑ v, (a v : ℚ)) = 5 * k := by
        rw [sumP]
        simp (config := {decide := true}) [a]
        ring
      rw [← Nat.cast_sum] at h
      exact_mod_cast h
    · rw [petersen_cost] at he
      have hh : (((blowup petersenGraph k).induce S).edgeSet.ncard : ℚ) = 2*k^2 := by
        rw [he]
        simp (config := {decide := true}) [a]
        ring
      exact_mod_cast hh
  · intro S hs
    by_cases hk : k = 0
    · simp [hk]
    obtain ⟨T, ht, h⟩ := blowup_round petersenGraph (Nat.pos_of_ne_zero hk) S (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card]
      omega)
    rw [Fintype.card_prod, Fintype.card_bool, ZMod.card] at ht
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (petersen_five T ht)).trans h

/-- Both families attain equality at exactly half the vertices. -/
def Tight {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  Fintype.card V = 10*k ∧ G.CliqueFree 3 ∧
  (∀ S : Set V, 2 * S.ncard + 1 ≥ 10*k →
    2*k^2 ≤ (G.induce S).edgeSet.ncard ∧ 50*(G.induce S).edgeSet.ncard ≥ (10*k)^2) ∧
  ∃ S : Set V, S.ncard = 5*k ∧ (G.induce S).edgeSet.ncard = 2*k^2 ∧
    50*(G.induce S).edgeSet.ncard = (10*k)^2

private lemma tight_of_least {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hn : Fintype.card V = 10*k) (ht : G.CliqueFree 3) (hl : LeastAt G (5*k) (2*k^2)) :
    Tight G k := by
  refine ⟨hn, ht, fun S hs => ?_, ?_⟩
  · have h := hl.2 S (by omega)
    exact ⟨h, by rw [show (10*k)^2 = 50*(2*k^2) by ring]; exact Nat.mul_le_mul_left _ h⟩
  · obtain ⟨S, hs, he⟩ := hl.1
    exact ⟨S, hs, he, by rw [he]; ring⟩

theorem blowupC5_tight (k : ℕ) : Tight (blowupC5 (2*k)) k := by
  apply tight_of_least _ _ _ (blowupC5_free _)
  · have h := blowupC5_exact (2*k)
    rw [show 5*(2*k)/2 = 5*k by omega, show 2*k/2 = k by omega,
      show 2*k*k = 2*k^2 by ring] at h
    exact h
  · rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    ring

theorem blowupPetersen_tight (k : ℕ) : Tight (blowupPetersen k) k :=
  tight_of_least _ _ (by rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, ZMod.card]) (blowupPetersen_free k) (blowupPetersen_exact k)

theorem sparseHalf_constant_necessary (p q : ℕ) (h : SparseHalfBound p q) :
    q ≤ 50 * p := by
  obtain ⟨hn, ht, hl, _⟩ := blowupC5_tight 1
  obtain ⟨S, hs, he⟩ := h _ _ ht
  rw [hn] at hs he
  have hh := (Nat.mul_le_mul_left q (hl S hs).1).trans he
  norm_num at hh
  omega

end Erdos128
