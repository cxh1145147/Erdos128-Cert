import Erdos128.Cert9.EmitCore
import Erdos128.Cert9.LayoutChecks

namespace Erdos128.Cert9.Emit
open Lean Elab Command Cert

private def masks7 : CoreM (Array Nat) := do
  let args := (← body (certName "sh7")).getAppArgs
  return digits 64 (← number args[0]!) (← number args[1]!)

-- Check just the neighbours of each vertex, stopping at the first mismatch.
private def preserves (g p : Nat) : Bool := Id.run do
  for j in [:7] do
    let row := g >>> (8*((p >>> (3*j)) &&& 7))
    let target := g >>> (8*j)
    for k in [:j] do
      if (row >>> ((p >>> (3*k)) &&& 7)) &&& 1 != (target >>> k) &&& 1 then return false
  return true

private def laneValues (autos : Array Nat) : Array Nat := Id.run do
  let basis := (Array.range 7).map fun j =>
    pack 16 (autos.map fun p => 1 <<< ((p >>> (24+3*j)) &&& 7))
  let mut xs := #[0]
  for x in basis do xs := xs ++ xs.map (· + x)
  return xs

elab "layoutSeven" : command => liftCoreM do
  -- Keep the same inline word table in Roots.mk as for the other roots.
  let words ← body (certName "words7")
  let perms := (← readTable words).extract 0 5040
  let mut groups := #[]
  let mut rows := #[]
  for g in ← masks7 do
    let a := perms.filter (preserves g)
    let n := a.size
    let i := rows.size
    if n < 100 then
      groups := groups.push (listExpr nat (a.map num))
    else
      let t ← packedTable (certName s!"action7_{i}") 48 128 a
      groups := groups.push (mkApp4 (mkConst ``List.map [.zero,.zero]) nat nat t
        (mkApp (mkConst ``List.range) (num n)))
    rows := rows.push (← packedTable (certName s!"lane7page{i}") (16*n)
      (max 1 (min 64 (1024/n))) (laneValues a))
  let autos ← lookup (certName "actions7") groups (mkApp (mkConst ``List [.zero]) nat)
  defineData (certName "rt7") (mkApp (mkConst ``Roots) (num 7))
    (mkApp3 (mkConst ``Roots.mk) (num 7) words autos)
  defineData (certName "lanes7") (mkConst ``Lanes)
    (← lookup (certName "laneTable7") rows (← mkArrow nat nat))

elab "vectorsSeven" : command => liftCoreM do
  let lanes ← leaves (← body (certName "lanes7")).bindingBody! 32
  let mut rows := #[]
  for g in ← masks7, lane in lanes do
    let xs ← readTable lane
    let width ← number lane.bindingBody!.appArg!.bindingBody!.getAppArgs[0]!
    let values := (subsets7 g).map fun m => xs[m]!
    rows := rows.push (← packedTable (certName s!"vec7page{rows.size}") width
      (max 1 (min 128 (16384/width))) values)
  defineData (certName "vectors7") (mkConst ``Lanes)
    (← lookup (certName "vectorTable7") rows (← mkArrow nat nat))

end Erdos128.Cert9.Emit
