import Erdos128.Cert9.EmitCore
import Erdos128.Cert9.StreamChecks

namespace Erdos128.Cert9.Emit
open Lean Elab Command

private structure Atlas where
  r : Nat
  k : Nat
  tiles : Array Nat
  perms : Array Nat
  keys : Array Nat
  modulus : Nat
  roots : Std.HashMap Nat Nat
  indices : Array (Array Nat)
  codes : Std.HashMap Nat Nat

private def atlas (r : Nat) : CoreM Atlas := do
  let sh := (← body (certName s!"sh{r}")).getAppArgs
  let masks := digits 64 (← number sh[0]!) (← number sh[1]!)
  let k := (9-r)/2
  let keys := digits 12 ((1 <<< r)*k) (← number sh[2]!)
  let modulus ← number sh[3]!
  let mut roots := {}
  let mut indices := #[]
  for g in masks, i in [:masks.size] do
    roots := Std.HashMap.insert roots g i
    if r == 7 then
      let mut ix := Array.replicate 128 0
      for m in subsets7 g, j in [:128] do ix := ix.set! m j
      indices := indices.push ix
    else
      let ix ← number (← body (certName s!"idx{r}_{i}"))
      indices := indices.push (digits 10 modulus ix)
  let d := (← body (certName s!"dict{r}")).getAppArgs
  let mut codes := {}
  for c in ← readTable d[1]!, i in [:(← number d[0]!)] do
    codes := Std.HashMap.insert codes c i
  let t := (← body (certName s!"tl{r}")).getAppArgs
  let tiles := (← readTable t[3]!).extract 0 (← number t[2]!)
  let perms ← readTable (← body (certName s!"rt{r}")).getAppArgs[1]!
  return { r, k, tiles, perms, keys, modulus, roots, indices, codes }

private def coordinate (a : Atlas) (ix : Array Nat) (g M p start : Nat) : Nat := Id.run do
  let mut deg := 0
  for j in [:a.k] do
    deg := deg + ((g >>> (p >>> (4*(start+j)) &&& 15)) &&& 4731607904558235517441)
  let mut sum := 0
  for j in [:a.k] do
    let v := 9 * (p >>> (4*(start+j)) &&& 15)
    sum := sum + a.keys[((M >>> v) &&& 511)*a.k + ((deg >>> v) &&& 511)]!
  return ix[sum % a.modulus]!

private def vertex (p q j : Nat) := (p >>> (4*((q >>> (3*j)) &&& 7))) &&& 15

private def keyAt (a : Atlas) (M deg x : Nat) :=
  a.keys[((M >>> x) &&& 511)*a.k + ((deg >>> x) &&& 511)]!

private def column9 (g v : Nat) := (g >>> v) &&& 4731607904558235517441

-- The two largest shards have two or three free vertices per side.
private def flag (a : Atlas) (ix : Array Nat) (g M p : Nat) :=
  let x := p &&& 15
  let y := p >>> 4 &&& 15
  let z := p >>> 8 &&& 15
  let d := column9 g x + column9 g y + (if a.k == 3 then column9 g z else 0)
  let sum := keyAt a M d (9*x) + keyAt a M d (9*y) +
    (if a.k == 3 then keyAt a M d (9*z) else 0)
  ix[sum % a.modulus]!

private def dictionarySlot (a : Atlas) (g p q : Nat) : Nat := Id.run do
  let v := vertex p q
  let mut M := column9 g (v 0)
  if a.r >= 3 then
    M := M + (column9 g (v 1) <<< 1) + (column9 g (v 2) <<< 2)
  if a.r >= 5 then
    M := M + (column9 g (v 3) <<< 3) + (column9 g (v 4) <<< 4)
  if a.r == 7 then
    M := M + (column9 g (v 5) <<< 5) + (column9 g (v 6) <<< 6)
  let row := fun j => ((M >>> (9*v j)) &&& 511) <<< (8*j)
  let mask := if a.r == 1 then 0 else row 0 + row 1 + row 2 +
    (if a.r >= 5 then row 3 + row 4 else 0) + (if a.r == 7 then row 5 + row 6 else 0)
  let i := a.roots[mask]!
  let ix := a.indices[i]!
  let sideKey := fun start => if a.k == 2 || a.k == 3 then flag a ix g M (p >>> (4*start))
    else coordinate a ix g M p start
  let x := sideKey a.r
  let y := sideKey (a.r+a.k)
  let e := if a.k == 1 then bit g (at9 p 7) (at9 p 8) else 0
  return a.codes[(i <<< 21) + (e <<< 20) + 1024 * min x y + max x y]!

private def reconstruct (a : Atlas) (g width w : Nat) : Stream9 × Nat × Nat := Id.run do
  let mut words := #[]
  let mut counts := #[]
  let mut loc : Std.HashMap Nat Nat := {}
  let mut u := #[]
  let hints := digits width a.tiles.size w
  for p in a.tiles, h in hints do
    let z := dictionarySlot a g p a.perms[h]!
    let j := loc.getD z words.size
    if j == words.size then
      loc := loc.insert z j
      words := words.push z
      counts := counts.push 0
    counts := counts.modify j (· + 1)
    u := u.push j
  return (⟨words.size, pack 24 words, pack 24 counts⟩, pack 13 hints, pack 10 u)

elab "orbitShard" r:num start:num step:num "[" ws:num,* "]" : command => liftCoreM do
  let r := r.getNat
  let a ← atlas r
  let gs ← readTable (← body (certName "graphs"))
  let width := if r == 1 then 0 else if r == 3 then 3 else if r == 5 then 7 else 13
  for w in ws.getElems, n in [:ws.getElems.size] do
    let j := start.getNat + n * step.getNat
    let (s, W, U) := reconstruct a gs[j]! width w.getNat
    let name := certName s!"stream{r}_{j}"
    defineData name (mkConst ``Stream9) (mkApp3 (mkConst ``Stream9.mk)
      (num s.size) (num s.words) (num s.counts))
    defineData (name.appendAfter "W") nat (num W)
    defineData (name.appendAfter "U") nat (num U)

end Erdos128.Cert9.Emit
