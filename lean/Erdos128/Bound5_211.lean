import Erdos128.Bound43

namespace Erdos128

theorem bound_5_211 : SparseHalfBound 5 211 :=
  bound_43.mono (by decide) (by decide)

theorem erdos_128_constant_5_211 : Erdos128RationalBound 5 211 :=
  (rational_iff 5 211).mpr bound_5_211

theorem middle_bound_5_211 : MiddleBound 5 211 221 377 := by
  intro V _ G _ ht _ _ _ _
  exact bound_5_211 V G ht

end Erdos128
