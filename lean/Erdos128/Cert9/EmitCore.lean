import Lean.Elab.Command

/- Only concrete data are emitted. The numerical checks in the importing
modules remain responsible for every equality used in the certificate. -/
namespace Erdos128.Cert9.Emit
open Lean

def certName (s : String) := Name.str `Erdos128.Cert9 s
def nat := mkConst ``Nat
def num := mkRawNatLit
def fn (e : Expr) := mkLambda `i .default nat e

def defineData (name : Name) (type value : Expr) : CoreM Unit := do
  addDecl (.defnDecl { name, levelParams := [], type, value, hints := .regular 1, safety := .safe })
  modifyEnv fun env => addNoncomputable env name

def body (n : Name) : CoreM Expr := do
  let .defnInfo d ← getConstInfo n | throwError "expected definition {n}"
  return d.value

def number (e : Expr) : CoreM Nat := do
  if let some n := e.rawNatLit? then return n
  if e.isAppOf ``OfNat.ofNat then
    if let some n := e.getAppArgs[1]!.rawNatLit? then return n
  if let some n := e.constName? then
    if let some v := (← body n).rawNatLit? then return v
  throwError "expected numerical literal"

def pack (width : Nat) (xs : Array Nat) :=
  xs.foldr (fun x a => x + (a <<< width)) 0

def digits (w count x : Nat) := Array.ofFn fun i : Fin count => (x >>> (w*i.val)) % (1 <<< w)

def branch (type : Expr) (mid : Nat) (l r : Expr) :=
  mkApp4 (mkConst ``cond [.one]) type (mkApp2 (mkConst ``Nat.ble) (.bvar 0) (num (mid-1))) l r

/-- Split long lookups into named functions every three levels. -/
private def build (name : Name) (type : Expr) (xs : Array Expr) (limit : Bool)
    (lo hi depth : Nat) : Nat → CoreM Expr
  | 0 => throwError "invalid lookup length {xs.size}"
  | fuel+1 => do
    if hi == lo+1 then return xs[lo]!
    let mid := (lo+hi)/2
    let bindHere := limit && depth == 0
    let next := if bindHere then 2 else depth-1
    let l ← build name type xs limit lo mid next fuel
    let r ← build name type xs limit mid hi next fuel
    let e := branch type mid l r
    if !bindHere then return e
    let aux := name.appendAfter s!"_{lo}_{hi}"
    defineData aux (← mkArrow nat type) (fn e)
    return mkApp (mkConst aux) (.bvar 0)

def lookup (name : Name) (xs : Array Expr) (type := nat) (limit := true) : CoreM Expr := do
  let depth := (xs.size-2).log2 % 3 + 1
  return fn (← build name type xs limit 0 xs.size depth 32)

-- Read only the lookup/table grammar emitted by the exporter. No evaluation
-- of arbitrary imported definitions is needed.
def leaves (e : Expr) : Nat → CoreM (Array Expr)
  | 0 => throwError "lookup too deep"
  | fuel+1 => do
    if e.isAppOf ``cond then
      return (← leaves e.appFn!.appArg! fuel) ++ (← leaves e.appArg! fuel)
    if e.isApp && e.appArg!.isBVar then
      if let some n := e.getAppFn.constName? then
        if n.getPrefix == `Erdos128.Cert9 then
          return ← leaves (← body n).bindingBody! fuel
    return #[e]

def readTable (e : Expr) : CoreM (Array Nat) := do
  let mut t := e.bindingBody!
  if t.isAppOf `Erdos128.Cert.force then t := t.appArg!.bindingBody!
  unless t.isAppOf `Erdos128.Cert.get do throwError "expected packed table"
  let width ← number t.getAppArgs[0]!
  let chunk ← number t.appArg!.appArg!
  let pages ← leaves t.getAppArgs[1]! 32
  let mut xs := #[]
  for page in pages do xs := xs ++ digits width chunk (← number page)
  return xs

def subsets7 (mask : Nat) : Array Nat := Id.run do
  let mut xs := #[]
  for m in [:128] do
    if (List.range 7).all fun i => m >>> i &&& 1 == 0 || (mask >>> (8*i)) &&& m == 0 then
      xs := xs.push m
  return xs


def packedTable (name : Name) (width chunk : Nat) (xs : Array Nat) : CoreM Expr := do
  let mut pages := #[]
  for j in [:(xs.size+chunk-1)/chunk] do
    let i := j*chunk
    pages := pages.push (num (pack width (xs.extract i (i+chunk))))
  let tree ← lookup name pages
  let index := mkApp2 (mkConst ``Nat.div) (.bvar 0) (num chunk)
  let offset := mkApp2 (mkConst ``Nat.mod) (.bvar 1) (num chunk)
  let read := mkApp3 (mkConst `Erdos128.Cert.get) (num width) tree.bindingBody! offset
  return fn (mkApp3 (mkConst `Erdos128.Cert.force) nat index (fn read))

def listExpr (type : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x tail => mkApp3 (mkConst ``List.cons [.zero]) type x tail)
    (mkApp (mkConst ``List.nil [.zero]) type)

end Erdos128.Cert9.Emit
