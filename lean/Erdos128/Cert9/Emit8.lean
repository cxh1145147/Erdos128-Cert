import Erdos128.Cert9.EmitCore
import Erdos128.Cert.Arithmetic

namespace Erdos128.Cert9.Emit
open Lean Elab Command Cert

def expand (width d bias x : Nat) : Nat :=
  pack 128 ((digits width d x).map (· + bias))

def factorsExpr (xs : List Nat) := listExpr nat (xs.toArray.map num)

def readCuts (xs : Array Nat) : CoreM (Array Cut) := do
  unless xs.size % 5 == 0 do throwError "incomplete cut"
  let mut cuts := #[]
  for j in [:xs.size:5] do
    cuts := cuts.push ⟨xs[j]!, xs[j+1]!, xs[j+2]!, xs[j+3]!, xs[j+4]!⟩
  return cuts

def cutExpr (c : Cut) :=
  mkApp5 (mkConst ``Cut.mk) (num c.weight) (num c.l) (num c.i) (num c.j) (num c.pattern)

elab "blockEight" id:ident d:num idx:ident "[" rows:num,* "]" low:num high:num
    "[" cuts:num,* "]" : command => liftCoreM do
  let name := certName id.getId.toString
  let d := d.getNat
  let xs := rows.getElems.toList.map fun x => expand 48 d 0 x.getNat
  let cs ← readCuts (cuts.getElems.map fun x => x.getNat)
  let mat ← lookup name ((Array.range (if xs.isEmpty then 1 else d)).map fun i =>
    num (fastRow d xs i)) nat false
  defineData name (mkConst ``Block) (mkAppN (mkConst ``Block.mk)
    #[num d, mkConst (certName idx.getId.toString), factorsExpr xs, mat, num low.getNat,
      num high.getNat, listExpr (mkConst ``Cut) (cs.map cutExpr)])

end Erdos128.Cert9.Emit
