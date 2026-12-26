import Erdos128.Cert9.Emit8
import Erdos128.Cert9.MatrixChecks

namespace Erdos128.Cert9.Emit
open Lean Elab Command Cert

private def splitExpr (s : SplitRow) :=
  mkApp2 (mkConst ``SplitRow.mk) (cutExpr s.cut) (num s.levels)

elab "blockNine" id:ident d:num idx:(ident <|> num) "[" rows:num,* "]" low:num high:num
    "[" cuts:num,* "]" l:num h:num : command => liftCoreM do
  let name := certName id.getId.toString
  let d := d.getNat
  let xs := rows.getElems.toList.map fun x => expand 48 d (2^47) x.getNat
  let cs ← readCuts (cuts.getElems.map fun x => x.getNat)
  let splits := cs.map fun c => SplitRow.mk c (expand 5 d 0 c.pattern)
  let b : Block9 := ⟨d, 0, xs, low.getNat, high.getNat, splits.toList, fun _ => 0, fun _ => 0⟩
  let mut m0 := fn (num 0)
  let mut m1 := m0
  let mut index := mkConst (certName idx.raw.getId.toString)
  -- Only root seven has a slice-dependent index and explicit matrices.
  if let some ix := idx.raw.isNatLit? then
    index := num ix
    let rowsAt := fun e => (Array.range d).map (combined b l.getNat h.getNat e)
    let a := rowsAt 0
    let z := rowsAt 1
    m0 ← lookup (name.appendAfter "_a") (a.map num)
    if a == z then m1 := m0
    else m1 ← lookup (name.appendAfter "_b") (z.map num)
  defineData name (mkConst ``Block9) (mkAppN (mkConst ``Block9.mk)
    #[num d, index, factorsExpr xs, num b.lower, num b.upper,
      listExpr (mkConst ``SplitRow) (splits.map splitExpr), m0, m1])

end Erdos128.Cert9.Emit
