import Erdos128.Cert9.LayoutChecks
import Erdos128.Cert.Lanes

namespace Erdos128.Cert9
open Cert Finset
set_option maxHeartbeats 2000000

lemma image_eq {r : Nat} (hr : r ≤ 8) (g p : Nat) : image r g p = imageMask r g p := by
  simp only [image,imageMask,force_eq,small_eq,total_eq]
  refine sum_congr rfl fun i _ => ?_
  let a : Fin 8 := ⟨at8 p i,Nat.mod_lt _ (by decide)⟩
  change (get 8 _ a) <<< (8*i.val) = _
  rw [gather_at _ _ _ _ _ hr le_rfl]
  simp only [one_mul,Nat.shiftLeft_eq,sum_mul,pow_add]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc,Nat.mul_comm (2^j.val)]

theorem checkActions_eq {r} (P : Roots r) (s : Shape) (i : Nat) (hr : r ≤ 8) :
    checkActions P s i = P.check s i := by
  simp only [checkActions,force_eq,image_eq hr,Roots.check,Roots.active]

end Erdos128.Cert9
