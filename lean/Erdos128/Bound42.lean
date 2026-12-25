import Erdos128.Bound5_211

namespace Erdos128

theorem bound_42 : SparseHalfBound 1 42 :=
  bound_5_211.mono (by decide) (by decide)

theorem erdos_128_constant_42 : Erdos128RationalBound 1 42 :=
  (rational_iff 1 42).mpr bound_42

theorem middle_bound_42 : MiddleBound 1 42 228 373 := by
  intro V _ G _ ht _ _ _ _
  exact bound_42 V G ht

end Erdos128
