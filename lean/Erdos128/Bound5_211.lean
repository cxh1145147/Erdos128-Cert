import Erdos128.Middle
import Erdos128.Cert.Slice221
import Erdos128.Cert.Slice270
import Erdos128.Cert.Slice285
import Erdos128.Cert.Slice292
import Erdos128.Cert.Slice297
import Erdos128.Cert.Slice301
import Erdos128.Cert.Slice305
import Erdos128.Cert.Slice310
import Erdos128.Cert.Slice315
import Erdos128.Cert.Slice322
import Erdos128.Cert.Slice330
import Erdos128.Cert.Slice340
import Erdos128.Cert.Slice352
import Erdos128.Cert.Slice370

namespace Erdos128

/-- Both closed intervals must have exactly the same endpoint at the join. -/
private theorem adjacent {x a b c : ℕ} {P : Prop}
    (left : a ≤ x → x ≤ b → P) (right : b ≤ x → x ≤ c → P)
    (lo : a ≤ x) (hi : x ≤ c) : P :=
  (le_total x b).elim (left lo) (fun h => right h hi)

/-- The fourteen closed bands also cover the open middle interval.
No independence-number or degree cap is needed inside a band. -/
theorem middle_bound_5_211 : MiddleBound 5 211 221 377 := by
  intro V _ G _ ht lo hi _ _
  have h := adjacent
    (adjacent
      (adjacent (adjacent (slice_221 V G ht) (slice_270 V G ht))
                (adjacent (slice_285 V G ht) (slice_292 V G ht)))
      (adjacent (adjacent (slice_297 V G ht) (slice_301 V G ht))
                (slice_305 V G ht)))
    (adjacent
      (adjacent (adjacent (slice_310 V G ht) (slice_315 V G ht))
                (adjacent (slice_322 V G ht) (slice_330 V G ht)))
      (adjacent (adjacent (slice_340 V G ht) (slice_352 V G ht))
                (slice_370 V G ht)))
    lo.le hi.le
  exact h.witness

theorem bound_5_211 : SparseHalfBound 5 211 :=
  middle_5_211 middle_bound_5_211

theorem erdos_128_constant_5_211 : Erdos128RationalBound 5 211 :=
  (rational_iff 5 211).mpr bound_5_211

end Erdos128
