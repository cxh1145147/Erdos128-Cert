import Erdos128.Cert.Trace

namespace Erdos128.Cert

variable {r k : Nat}

/- Expand the two bias terms in a packed Gram row. All intermediate
sums can be evaluated on naturals, with a single final subtraction. -/
def naturalSum (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a::L => Nat.add (f a) (naturalSum f L)

def unsignedRow (digit : Nat → Nat) (N U B : Nat) (L : List Nat) :=
  let u := Nat.mul N U
  let p := Nat.add (Nat.mul N B)
    (Nat.add (naturalSum (fun x => Nat.mul (digit x) x) L) (Nat.mul (Nat.mul L.length u) U))
  let n := Nat.add (Nat.mul (naturalSum digit L) u) (Nat.mul (naturalSum id L) U)
  Nat.sub p n

def fastRow (d : Nat) (L : List Nat) (i : Nat) :=
  unsignedRow (fun x => Nat.mod (Nat.shiftRight x (Nat.mul 128 i))
    340282366920938463463374607431768211456) (ones d) 1099511627776 1267650600228229401496703205376 L

def Block.fastOK (b : Block) (k : Nat) : Bool :=
  (0 < b.dim) && factorsOK b.dim b.factors &&
  every b.dim (fun i => b.mat i == fastRow b.dim b.factors i) &&
  (b.cuts.all fun c => (0 < c.l) && (0 < c.i) && (0 < c.j)) &&
  ((k == 1) || (b.lower == 0 && b.upper == 0 && b.cuts.isEmpty))

def Test.fastOK {r k} (T : Test r k) :=
  (0 < T.shape.count) && every T.shape.count (fun i => (T.blocks i).fastOK k)

def indexOf (c : Nat) := Nat.shiftRight c 26
def eOf (c : Nat) := Nat.mod (Nat.shiftRight c 25) 2
def fOf (c : Nat) := Nat.mod (Nat.shiftRight c 24) 2
def aOf (c : Nat) := Nat.mod (Nat.shiftRight c 12) 4096
def bOf (c : Nat) := Nat.mod c 4096

/-- The sum of the multiplicities is needed to remove the bias. Each
contribution is 1 modulo 2^16-1, and their number is below the modulus. -/
def mass (V : Stream) := V.counts % 65535

/- Expand the cut in the translated levels A = a+l, B = b+l. At
den*h ≥ 8000*num, the positive and negative parts use only natural numbers.
Subtraction is delayed until after adding the biased Gram digit. -/
def level (c : Cut) (x : Nat) :=
  Nat.mod (Nat.mod (Nat.shiftRight c.pattern (Nat.mul 5 x)) 32) (Nat.add (Nat.mul 2 c.l) 1)

def gain (c : Cut) (num den h e x y : Nat) :=
  let K := Nat.sub (Nat.mul den h) (Nat.mul 8000 num)
  let u := Nat.mul (Nat.add c.i c.j) c.l
  let t := Nat.mul c.i c.j
  let A := level c x
  let B := level c y
  Nat.mul c.weight (Nat.add (Nat.mul (Nat.mul K u) u)
    (Nat.mul (Nat.add (Nat.mul (Nat.mul (Nat.mul 1000 den) t) e) (Nat.mul (Nat.mul K c.j) c.j)) (Nat.mul A B)))

def loss (c : Cut) (num den h x y : Nat) :=
  let K := Nat.sub (Nat.mul den h) (Nat.mul 8000 num)
  let u := Nat.mul (Nat.add c.i c.j) c.l
  let t := Nat.mul c.i c.j
  let A := level c x
  let B := level c y
  Nat.mul c.weight (Nat.add (Nat.mul (Nat.mul (Nat.mul 8000 num) t) (Nat.mul A B))
    (Nat.mul (Nat.mul (Nat.mul K c.j) u) (Nat.add A B)))

def foldNat (f : Cut → Nat) : List Cut → Nat
  | [] => 0
  | c::cs => Nat.add (f c) (foldNat f cs)

def offsetPos (B : Block) (num den h e x y : Nat) :=
  Nat.add (Nat.add (Nat.mul B.lower (Nat.mul 1000 e)) (Nat.mul B.upper h))
    (foldNat (fun c => gain c num den h e x y) B.cuts)

def offsetNeg (B : Block) (num den l h e x y : Nat) :=
  Nat.add (Nat.add (Nat.mul B.upper (Nat.mul 1000 e)) (Nat.mul B.lower l))
    (foldNat (fun c => loss c num den h x y) B.cuts)

def entry (T : Test r k) (num den l h c : Nat) : Int :=
  force (Nat.mod (indexOf c) T.shape.count) fun i =>
    let b := T.blocks i
    let x := aOf c
    let y := bOf c
    if eOf c == fOf c then
      2 * b.value num den l h (eOf c) x y
    else b.value num den l h (eOf c) x y + b.value num den l h (fOf c) y x

def item6 {r k} (T : Test r k) (num den l h c : Nat) : Nat :=
  if (Nat.beq (eOf c) (fOf c) && Nat.ble (Nat.mul 8000 num) (Nat.mul den h)) then
    force (Nat.mod (indexOf c) T.shape.count) fun i =>
    let B := T.blocks i
    force (Nat.mod (Nat.mod (Nat.shiftRight B.index (Nat.mul 8 (aOf c))) 256) B.dim) fun x =>
    force (Nat.mod (Nat.mod (Nat.shiftRight B.index (Nat.mul 8 (bOf c))) 256) B.dim) fun y =>
    force (eOf c) fun e =>
      let digit := Nat.mod (Nat.shiftRight (B.mat x) (Nat.mul 128 y)) 340282366920938463463374607431768211456
      Nat.mul 2 (Nat.sub (Nat.add digit (offsetPos B num den h e x y)) (offsetNeg B num den l h e x y))
  else (entry T num den l h c + 2*bias).toNat

def item {r k} (T : Test r k) (c : Nat) : Nat :=
  force (Nat.mod (Nat.shiftRight c 26) T.shape.count) fun i =>
    let B := T.blocks i
    let x := Nat.mod (Nat.mod (Nat.shiftRight B.index (Nat.mul 8 (aOf c))) 256) B.dim
    let y := Nat.mod (Nat.mod (Nat.shiftRight B.index (Nat.mul 8 (bOf c))) 256) B.dim
    force x fun z => Nat.mod (Nat.shiftRight (B.mat z) (Nat.mul 128 y)) 340282366920938463463374607431768211456

def accum (f : Nat → Nat) (V : Stream) :=
  total V.size fun j => Nat.mul (Nat.mod (Nat.shiftRight V.counts (Nat.mul 16 j)) 65536)
    (force (Nat.mod (Nat.shiftRight V.words (Nat.mul 32 j)) 4294967296) f)

def estimate (T : Test r k) (num den l h : Nat) (V : Stream) : Int :=
  if k == 1 then (accum (item6 T num den l h) V : Int) - 2 * bias * mass V
  else 2 * ((accum (item T) V : Int) - bias * mass V)

end Erdos128.Cert
