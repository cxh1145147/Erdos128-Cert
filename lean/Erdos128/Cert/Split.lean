import Erdos128.Basic
import Mathlib.Tactic.FieldSimp

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Erdos128.Cert
set_option maxHeartbeats 1200000

variable {V : Type} [Fintype V] (G : SimpleGraph V) {p q : ℕ}

/-- An unnormalized test for a half, with total mass scaled by d. -/
lemma half_test (bad : ¬ FractionalGood G p q) (x : V → ℚ) {d : ℚ}
    (hd : 0 < d) (box : ∀ i, 0 ≤ x i ∧ x i ≤ 2*d)
    (mass : ∑ i, x i = d * Fintype.card V) :
    8 * p * (Fintype.card V : ℚ)^2 * d^2 ≤ q * pairCost G x x := by
  by_contra! h
  apply bad
  refine ⟨fun i => (2*d)⁻¹ * x i, fun i => ?_, ?_, ?_⟩
  · dsimp only
    rw [inv_mul_eq_div]
    exact ⟨div_nonneg (box i).1 (by positivity), (div_le_one (by positivity)).2 (box i).2⟩
  · rw [← mul_sum, mass]
    field_simp
  · rw [cost_scale, cost]
    field_simp
    linarith

def splitTerm (p q : ℕ) (H t e x y : ℚ) :=
  q * (e * (1+x)*(1+y) - H*(x+y) + H*(t+x*y/t)) -
    8*p*(1+x*y+t+x*y/t)

/-- The split inequality, before averaging over the root tuple. -/
theorem split_nonneg (bad : ¬ FractionalGood G p q)
    {H t : ℚ} (hi : 2 * (G.edgeSet.ncard : ℚ) ≤ H * (Fintype.card V : ℚ)^2)
    (ht : 0 < t) (s : V → ℚ) (hs : ∀ v, -1 ≤ s v ∧ s v ≤ 1) :
    0 ≤ ∑ i, ∑ j, splitTerm p q H t (arc G i j) (s i) (s j) := by
  let n : ℚ := Fintype.card V
  have hn : 0 < n := by
    by_contra! h
    have h0 : n = 0 := le_antisymm h (by unfold n; positivity)
    exact bad ⟨fun _ => 0, by simp, by simpa only [sum_const_zero, mul_zero] using h0.symm,
      by simp [cost, pairCost]; positivity⟩
  have low := half_test G bad (fun _ => 1) (d := 1) (by norm_num)
    (by norm_num) (by simp)
  simp only [pairCost,one_mul,mul_one,one_pow,arc_sum] at low
  have HH : 0 ≤ q * H - 8 * (p : ℚ) := by
    apply nonneg_of_mul_nonneg_left _ (sq_pos_of_pos hn)
    change _ ≤ H * n^2 at hi
    change 8 * p * n^2 ≤ _ at low
    linarith only [low, mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℚ) q)]
  let S := (∑ i, s i) / n
  have sm : ∑ i, s i = S * n := (div_mul_cancel₀ _ hn.ne').symm
  let x := fun i => 1 + s i
  have eq : (∑ i, ∑ j, splitTerm p q H t (arc G i j) (s i) (s j)) =
      q * (pairCost G x x - 2*H*S*n^2 + H*(t+S^2/t)*n^2) -
        8*p*(1+S^2+t+S^2/t)*n^2 := by
    have he (i j : V) : arc G i j * (1+s i) * (1+s j) = x i * (arc G i j * x j) := by
      dsimp [x]; ring
    simp only [splitTerm, he, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
      div_eq_mul_inv, sum_const, card_univ, nsmul_eq_mul, sm, pairCost]
    unfold n
    ring
  rw [eq]
  have gap (u : ℚ) : 0 ≤ (q * H - 8 * (p : ℚ)) * ((t-u)^2/t) * n^2 :=
    mul_nonneg (mul_nonneg HH (div_nonneg (sq_nonneg _) ht.le)) (sq_nonneg _)
  have idiv (u : ℚ) : (t-u)^2/t = t + u^2/t - 2*u := by field_simp; ring
  by_cases h : 0 ≤ S
  · have h1 := half_test G bad x (d := 1+S) (by linarith)
      (fun i => by dsimp [x]; constructor <;> linarith [hs i])
      (by simp only [x, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sm]; unfold n; ring)
    have h2 := gap S
    rw [idiv] at h2
    change 8 * p * n^2 * _ ≤ _ at h1
    linarith only [h1,h2]
  · let y := fun i => 1+s i-2*S
    let z := fun i => 1-s i
    have hy := half_test G bad y (d := 1-S) (by linarith)
      (fun i => by dsimp [y]; constructor <;> linarith [hs i])
      (by simp only [y, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
        nsmul_eq_mul, sm]; unfold n; ring)
    have hz := half_test G bad z (d := 1-S) (by linarith)
      (fun i => by dsimp [z]; constructor <;> linarith [hs i])
      (by simp only [z, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sm]; unfold n; ring)
    have comb : pairCost G y y - S * pairCost G z z =
        (1-S)*(pairCost G x x - 4*S*(2*(G.edgeSet.ncard : ℚ))) := by
      rw [← arc_sum]
      simp only [pairCost, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      dsimp [x,y,z]; ring
    have bound : 8*p*n^2*(1-S)^2 ≤
        q*(pairCost G x x - 4*S*(2*(G.edgeSet.ncard : ℚ))) := by
      apply (mul_le_mul_iff_right₀ (show 0 < 1-S by linarith)).mp
      unfold n
      linarith only [hy, mul_le_mul_of_nonneg_left hz (show 0 ≤ -S by linarith),
        congrArg (fun w => (q : ℚ) * w) comb]
    have h2 := gap (-S)
    rw [idiv, neg_sq] at h2
    change _ ≤ H * n^2 at hi
    linarith only [bound,h2,mul_le_mul_of_nonneg_left hi
      (show 0 ≤ (q : ℚ)*(-S) by exact mul_nonneg (by positivity) (by linarith))]
end Erdos128.Cert
