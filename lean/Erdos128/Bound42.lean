import Erdos128.Middle
import Erdos128.Cert.Slice228
import Erdos128.Cert.Slice280
import Erdos128.Cert.Slice300
import Erdos128.Cert.Slice310
import Erdos128.Cert.Slice320
import Erdos128.Cert.Slice330
import Erdos128.Cert.Slice340
import Erdos128.Cert.Slice350

namespace Erdos128

/-- Both closed intervals must have exactly the same endpoint at the join. -/
private theorem adjacent {x a b c : ℕ} {P : Prop}
    (left : a ≤ x → x ≤ b → P) (right : b ≤ x → x ≤ c → P)
    (lo : a ≤ x) (hi : x ≤ c) : P :=
  (le_total x b).elim (left lo) (fun h => right h hi)

theorem middle_bound_42 : MiddleBound 1 42 228 373 := by
  intro V _ G _ ht lo hi _ _
  have h := adjacent
    (adjacent (adjacent (slice_228 V G ht) (slice_280 V G ht))
              (adjacent (slice_300 V G ht) (slice_310 V G ht)))
    (adjacent (adjacent (slice_320 V G ht) (slice_330 V G ht))
              (adjacent (slice_340 V G ht) (slice_350 V G ht)))
    lo.le hi.le
  exact h.witness

theorem bound_42 : SparseHalfBound 1 42 :=
  middle_42 middle_bound_42

theorem erdos_128_constant_42 : Erdos128RationalBound 1 42 :=
  (rational_iff 1 42).mpr bound_42

end Erdos128
