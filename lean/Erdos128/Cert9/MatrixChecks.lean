import Erdos128.Cert.Arithmetic

namespace Erdos128.Cert9
open Cert

variable {r k : Nat}

/- The same radix as the certified eight-board rows, with 48 rather
than 40 magnitude bits. The Gram bound is at most 2^104. -/
def center : Int := 2^48
def pad : Int := 2^112

def factorW (x i : Nat) : Int := get 128 x i - center
def rowW (d : Nat) (L : List Nat) (i : Nat) : Nat :=
  (pad * ones d + (L.map fun x =>
    factorW x i * ((x : Int) - center * ones d)).sum).toNat

def gramW (L : List Nat) (i j : Nat) :=
  (L.map fun x => factorW x i * factorW x j).sum

def factorsOKW (d : Nat) (L : List Nat) : Bool :=
  (L.length ≤ 256) && L.all fun x => (x < (1 <<< (128*d))) &&
    every d (fun i => get 128 x i < (1 <<< 49))

def fastWide (d : Nat) (L : List Nat) (i : Nat) :=
  unsignedRow (fun x => Nat.mod (Nat.shiftRight x (Nat.mul 128 i))
    340282366920938463463374607431768211456) (ones d) 281474976710656 5192296858534827628530496329220096 L

/-- A split carries its translated levels at the matrix stride as well
as the original five-bit pattern. Only the latter enters the graph proof. -/
structure SplitRow where
  cut : Cut
  levels : Nat

def SplitRow.ok (a : SplitRow) (d : Nat) :=
  (0 < a.cut.l) && (0 < a.cut.i) && (0 < a.cut.j) &&
  (a.levels < 1 <<< (128*d)) &&
  every d (fun y => get 128 a.levels y == level a.cut y)

structure Block9 where
  dim : Nat
  index : Nat
  factors : List Nat
  lower : Nat
  upper : Nat
  cuts : List SplitRow
  mat0 : Nat → Nat
  mat1 : Nat → Nat

def Block9.base (b : Block9) : Block :=
  ⟨b.dim,0,[],fun _ => 0,b.lower,b.upper,b.cuts.map SplitRow.cut⟩

/- At fixed x each positive or negative part is affine in the translated
level at y. Evaluating on the vector of ones and a whole level vector
therefore produces a full row with two large multiplications. -/
structure Affine where
  const : Nat
  slope : Nat

def Affine.atPair (f : Affine) (n z : Nat) :=
  Nat.add (Nat.mul f.const n) (Nat.mul f.slope z)

def pos (h e x : Nat) (c : Cut) : Affine :=
  let K := Nat.sub (Nat.mul 43 h) 8000
  let u := Nat.mul (Nat.add c.i c.j) c.l
  let t := Nat.mul c.i c.j
  ⟨Nat.mul c.weight (Nat.mul (Nat.mul K u) u),
    Nat.mul c.weight (Nat.mul (Nat.add (Nat.mul (Nat.mul 43000 t) e)
      (Nat.mul (Nat.mul K c.j) c.j)) (level c x))⟩

def neg (h x : Nat) (c : Cut) : Affine :=
  let K := Nat.sub (Nat.mul 43 h) 8000
  let u := Nat.mul (Nat.add c.i c.j) c.l
  let t := Nat.mul c.i c.j
  let a := Nat.mul (Nat.mul K c.j) u
  ⟨Nat.mul c.weight (Nat.mul a (level c x)),
    Nat.mul c.weight (Nat.add (Nat.mul (Nat.mul 8000 t) (level c x)) a)⟩

def fold (f : Cut → Affine) (n : Nat) (z : SplitRow → Nat) : List SplitRow → Nat
  | [] => 0
  | a::as => Nat.add ((f a.cut).atPair n (z a)) (fold f n z as)

def offsets (v : Nat) (f : Cut → Affine) (as : List SplitRow) (n : Nat) (z : SplitRow → Nat) :=
  Nat.add (Nat.mul v n) (fold f n z as)

def plus (b : Block9) (h e x : Nat) :=
  offsets (Nat.add (Nat.mul b.lower (Nat.mul 1000 e)) (Nat.mul b.upper h)) (pos h e x) b.cuts

def minus (b : Block9) (l h e x : Nat) :=
  offsets (Nat.add (Nat.mul b.upper (Nat.mul 1000 e)) (Nat.mul b.lower l)) (neg h x) b.cuts

def lv (y : Nat) (a : SplitRow) := level a.cut y

def Block9.ix (b : Block9) (a : Nat) :=
  Nat.mod (Nat.mod (Nat.shiftRight b.index (Nat.mul 10 a)) 1024) b.dim

def Block9.mat (b : Block9) (e x : Nat) :=
  if Nat.beq e 0 then b.mat0 x else b.mat1 x

def combined (b : Block9) (l h e x : Nat) :=
  Nat.sub (Nat.add (fastWide b.dim b.factors x)
    (plus b h e x (ones b.dim) SplitRow.levels))
    (minus b l h e x (ones b.dim) SplitRow.levels)

def rowOK (b : Block9) (l h e x : Nat) :=
  (plus b h e x 1 (fun _ => 32) < 2^110) &&
  (minus b l h e x 1 (fun _ => 32) < 2^110) &&
  (b.mat e x == combined b l h e x)

def Block9.ok (b : Block9) (k l h : Nat) :=
  (0 < b.dim) && factorsOKW b.dim b.factors &&
  (b.cuts.all (fun a => a.ok b.dim)) &&
  (if k == 1 then every 2 fun e => every b.dim fun x => rowOK b l h e x
   else b.lower == 0 && b.upper == 0 && b.cuts.isEmpty)

/-- Only the two bridge matrices are stored. Other roots use entire
packed Gram rows evaluated directly from the short list of factors. -/
def Block9.lookup (b : Block9) (k e a d : Nat) :=
  force (b.ix a) fun x =>
    let row := if k == 1 then b.mat e x else fastWide b.dim b.factors x
    Nat.mod (Nat.shiftRight row (Nat.mul 128 (b.ix d))) 340282366920938463463374607431768211456

structure Family (r k : Nat) where
  shape : Shape
  blocks : Nat → Block9

def Family.block (t : Family r k) (i : Nat) := t.blocks (Nat.mod i t.shape.count)

def Family.Valid (t : Family r k) (l h : Nat) :=
  0 < t.shape.count ∧ ∀ i : Fin t.shape.count, (t.blocks i).ok k l h = true

end Erdos128.Cert9
