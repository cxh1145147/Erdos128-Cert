import Erdos128.Cert.Compute

open Equiv Finset
namespace Erdos128.Cert
set_option maxHeartbeats 2000000
variable {r k : Nat}

theorem score_eq {P : Roots r} (ok : P.ok = true) {T : Test r k}
    (ha : acts P T.shape) {t : Tiles r k} (ht : t.valid = true)
    (num den l h g W : Nat) (hw : validOrder t P T.shape g W = true) :
    orbit T num den l h (board8 g) = (k.factorial:ℚ)^2 * score t P T num den l h g W := by
  rw [tile_sum ht,score,sum_range_list,Int.cast_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  let p := t.word i
  let w := get 16 W i
  have H : goodOrder P T.shape g p w = true := all_at hw i
  simp only [goodOrder,Bool.and_eq_true,decide_eq_true_eq] at H
  let j : Fin T.shape.count := ⟨_,H.1.2⟩
  let d := Roots.order ok ⟨_,H.1.1⟩
  let a := Tiles.label ht i
  let u := normalize P T.shape p w
  have hu (s : Fin r) : u s = (R a (d s)).val := rfl
  have H' : Witness g (R a ∘ d) T.shape j :=
    fun s z => eq_of_beq (all_at (all_at H.2 s) z)
  have hx (s : Fin k) : left r p s = (X a s).val := rfl
  have hy (s : Fin k) : right r k p s = (Y a s).val := rfl
  have hb : run P T num den l h g p w =
      ∑ z : Perm (Fin r), (T.term num den l h (board8 g) ((R a ∘ d) ∘ z) (X a) (Y a) +
        T.term num den l h (board8 g) ((R a ∘ d) ∘ z) (Y a) (X a)) := by
    rw [sum_add_distrib, sum_roots ok ha num den l h g (R a ∘ d) _ _ u _ _ hu hx hy j H',
      sum_roots ok ha num den l h g (R a ∘ d) _ _ u _ _ hu hy hx j H']
    rfl
  rw [hb,Int.cast_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft d).symm _ _ fun z => by
    simp only [Equiv.mulLeft_symm_apply]
    have e : d ∘ ⇑(d⁻¹ * z) = z := by funext i; simp
    simp only [Function.comp_assoc, e]
    rfl

end Erdos128.Cert
