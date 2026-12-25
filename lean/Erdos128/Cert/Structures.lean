import Erdos128.Cert.Core

namespace Erdos128.Cert

variable {r k : Nat}

def radix : Nat := 2^128
def unitBias : Int := 2^40
def bias : Int := 2^100

def ones (n : Nat) := (((1 : Nat) <<< (128*n))-1) / (radix-1)

def factor (x i : Nat) : Int := get 128 x i - unitBias
def row (d : Nat) (L : List Nat) (i : Nat) : Nat :=
  (bias * ones d + (L.map fun x =>
    factor x i * ((x : Int) - unitBias * ones d)).sum).toNat

def gram (L : List Nat) (i j : Nat) :=
  (L.map fun x => factor x i * factor x j).sum

def factorsOK (d : Nat) (L : List Nat) : Bool :=
  (L.length ≤ 256) && L.all fun x => (x < (1 <<< (128*d))) &&
    every d (fun i => get 128 x i < (1 <<< 41))

/-- Signed weights in [-l,l] encoded by translating the interval to start at zero. -/
structure Cut where
  weight : Nat
  l : Nat
  i : Nat
  j : Nat
  pattern : Nat

def Cut.z (c : Cut) (x : Nat) : Int :=
  ↑(get 5 c.pattern x % (2*c.l+1)) - (c.l : Int)

def Cut.eval (c : Cut) (num den h e x y : Nat) : Int :=
  let a := c.z x
  let b := c.z y
  let l : Int := c.l
  let i : Int := c.i
  let j : Int := c.j
  let t := i*j
  let u := i*i*l*l+j*j*a*b
  c.weight * ((den : Int) * (1000*t*e*(a+l)*(b+l) + h*(u-t*l*(a+b))) -
    8000 * (num : Int) * (t*(l*l+a*b)+u))

structure Block where
  dim : Nat
  index : Nat
  factors : List Nat
  mat : Nat → Nat
  lower : Nat
  upper : Nat
  cuts : List Cut

def Block.ix (b : Block) (x : Nat) := get 8 b.index x % b.dim

def Block.lin (b : Block) (num den l h e x y : Nat) : Int :=
  (b.lower : Int) * (1000*(e:Int)-l) + (b.upper : Int)*(h-1000*(e:Int)) +
    (b.cuts.map fun c => c.eval num den h e x y).sum

def Block.ok (b : Block) (k : Nat) : Bool :=
  (0 < b.dim) && factorsOK b.dim b.factors &&
  every b.dim (fun i => b.mat i == row b.dim b.factors i) &&
  (b.cuts.all fun c => (0 < c.l) && (0 < c.i) && (0 < c.j)) &&
  ((k == 1) || (b.lower == 0 && b.upper == 0 && b.cuts.isEmpty))

def Block.value (b : Block) (num den l h e a d : Nat) : Int :=
  let x := b.ix a
  let y := b.ix d
  (get 128 (b.mat x) y : Int) - bias + b.lin num den l h e x y

/-- The key of a free tuple is a sum of vertex contributions. Collisions
would just identify two flags. No completeness assumption on the keys. -/
structure Shape where
  count : Nat
  codes : Nat
  key : Nat
  modulus : Nat
  table : Nat
  denom : Nat

def Shape.mask (s : Shape) (i : Nat) := get 64 s.codes i
def Shape.select (s : Shape) (a : Nat) := get 8 s.table (a % s.denom) % s.count

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

structure Test (r k : Nat) where
  shape : Shape
  blocks : Nat → Block

def Test.ok (t : Test r k) := (0 < t.shape.count) &&
  every t.shape.count (fun i => (t.blocks i).ok k)

/-- A transversal for permutations of the roots, permutations within each
half, and interchange of the halves. The witness order on the roots can
be changed separately for each host. -/
structure Tiles (r k : Nat) where
  size : Nat
  word : Nat → Nat

def tag (k p a : Nat) := total k fun i => 1 <<< at8 p (a+i)
def sortKey (r k p : Nat) := 256 * tag k p r + tag k p (r+k)

def Tiles.valid (t : Tiles r k) : Bool :=
  (r+k+k == 8) && (t.size * (fact r) * 2 * (fact k) * (fact k) == 40320) &&
  every t.size fun i =>
    let p := t.word i
    permOK 8 p && (tag k p r < tag k p (r+k)) &&
      ((i == 0) || (sortKey r k (t.word (i-1)) < sortKey r k p))

/-- All root permutations in increasing order of the low 24 bits. -/
structure Roots (r : Nat) where
  word : Nat → Nat
  autos : Nat → List Nat

def Roots.ok (P : Roots r) := (r ≤ 8) && every (fact r) fun i =>
  permOK r (P.word i) &&
  ((i == 0) || (P.word (i-1) % 16777216 < P.word i % 16777216)) &&
  (P.word i % 16777216 == total r fun a => at8 (P.word i) a <<< (3*a))

def imageMask (r g p : Nat) :=
  total r fun i => total r fun j =>
    (adj g (at8 p i) (at8 p j)).toNat <<< (8*i+j)

def Roots.active (P : Roots r) (s : Shape) (i : Nat) :=
  ((List.range (fact r)).map P.word).filter fun p =>
    let a := imageMask r (s.mask i) p
    a == s.mask (s.select a)

def Roots.check (P : Roots r) (s : Shape) (i : Nat) :=
  (P.active s i == P.autos i) && (P.autos i).all fun p =>
    s.select (imageMask r (s.mask i) p) == i

def acts (P : Roots r) (s : Shape) :=
  ∀ i : Fin s.count, P.check s i = true

end Erdos128.Cert
