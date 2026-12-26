import Erdos128.Cert9.EmitCore
import Erdos128.Cert9.ScanChecks

namespace Erdos128.Cert9.Emit
open Lean Elab Command Cert

private def matrixRows (r d : Nat) (args : Array Expr) :
    CoreM (Array Nat × Array Nat) := do
  if r == 7 then
    let read := fun e : Expr => do
      let rows ← leaves e.bindingBody! 32
      rows.mapM number
    return (← read args[6]!, ← read args[7]!)
  let mut t := args[2]!
  let mut xs := #[]
  for _ in [:256] do
    if t.isAppOf ``List.nil then break
    xs := xs.push (← number t.appFn!.appArg!)
    t := t.appArg!
  unless t.isAppOf ``List.nil do throwError "malformed factors"
  let rows := (Array.range d).map (fastWide d xs.toList)
  return (rows, rows)

-- The vector digit width encodes the number of 16-bit stabilizer lanes.
-- Apply the block's quotient once per vector and reuse it for all its pairs.
private def coordinates (t : Expr) (modulus index d : Nat) :
    CoreM (Nat × Array (Array Nat)) := do
  let mut read := t.bindingBody!
  if read.isAppOf ``force then read := read.appArg!.bindingBody!
  let n := (← number read.getAppArgs[0]!)/16
  let ix := digits 10 modulus index
  let xs ← readTable t
  return (n, xs.map fun x => (digits 16 n x).map fun h => ix[h % modulus]! % d)

private def packedSlots (l r : Nat) : CoreM (Array Nat) := do
  let sh := (← body (certName s!"sh{r}")).getAppArgs
  let modulus ← number sh[3]!
  let dict := (← body (certName s!"dict{r}")).getAppArgs
  let codes := (← readTable dict[1]!).extract 0 (← number dict[0]!)
  let vec := dict[2]!
  let table ← if vec.isConst then body vec.constName! else pure vec
  let vectors ← leaves table.bindingBody! 32
  let mut slots := #[]
  for t in vectors, i in [:vectors.size] do
    let b := (← body (certName s!"odd{l}_{r}_{i}")).getAppArgs
    let d ← number b[0]!
    let index ← if r == 7 then number b[1]! else number (← body b[1]!.constName!)
    let (n, coords) ← coordinates t modulus index d
    let (a, b) ← matrixRows r d b
    let offset : Nat := n * 2^112
    for j in [slots.size:codes.size] do
      let c := codes[j]!
      if root c != i then break
      let rows := if link c == 0 then a else b
      let mut sum := 0
      for x in coords[fstKey c]!, y in coords[sndKey c]! do
        sum := sum + get 128 rows[x]! y
      let value := (sum : Int) - offset
      unless -(baseShift : Int) ≤ value && value < 2^96 - (baseShift : Int) do
        throwError "cache overflow at {l}/{r}/{j}"
      slots := slots.push (value + baseShift).toNat
  unless slots.size == codes.size do throwError "incomplete dictionary traversal"
  return slots

elab "cachePages" l:num r:num : command => liftCoreM do
  let name := certName s!"m{l.getNat}_{r.getNat}"
  let slots ← packedSlots l.getNat r.getNat
  defineData name (← mkArrow nat nat) (← packedTable name 96 128 slots)

end Erdos128.Cert9.Emit
