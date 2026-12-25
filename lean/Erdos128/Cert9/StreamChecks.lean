import Erdos128.Cert9.BoardChecks

namespace Erdos128.Cert9
open Cert

variable {r k : Nat}

/-- A transversal for permutations of the roots, permutations within each
half, and interchange of the halves. The witness order on the roots can
be changed separately for each host. -/
structure Tiles9 (r k : Nat) where
  size : Nat
  word : Nat → Nat

def tag_9 (k p a : Nat) := total k fun i => 1 <<< at9 p (a+i)
def sortKey_9 (r k p : Nat) := 512 * tag_9 k p r + tag_9 k p (r+k)

def Tiles9.valid (t : Tiles9 r k) : Bool :=
  (r+k+k == 9) && (t.size * (fact r) * 2 * (fact k) * (fact k) == 362880) &&
  every t.size fun i =>
    let p := t.word i
    perm9OK 9 p && (tag_9 k p r < tag_9 k p (r+k)) &&
      ((i == 0) || (sortKey_9 r k (t.word (i-1)) < sortKey_9 r k p))

def byte9 (u j : Nat) := Nat.mod (Nat.shiftRight u (Nat.mul 9 j)) 512

/-- Gather a column into one bit of each of the nine rows. -/
def column_9 (g x j : Nat) :=
  Nat.shiftLeft (Nat.land (Nat.shiftRight g x) 4731607904558235517441) j

/-- With scale 1 we concatenate adjacency bits, with scale 0 we add degrees. -/
def gather_9 (n g scale : Nat) (x : Nat → Nat) :=
  small n fun j => column_9 g (x j) (Nat.mul scale j)

/-- Evaluate all automorphisms together. The degrees, like the root masks,
are gathered for all vertices at once. -/
def lanes_9 (k g M : Nat) (A : Nat → Nat) (x : Nat → Nat) :=
  force (gather_9 k g 0 x) fun D =>
    small k fun j => force (x j) fun v =>
      A (Nat.add (Nat.mul (byte9 M v) k) (byte9 D v))

/-- One dictionary entry covers an entire root stabilizer. Each side
stores the additive flag key in every automorphism lane, before reduction.
The two ten-bit coordinates need only name these packed vectors. -/
structure Dict where
  size : Nat
  code : Nat → Nat
  vec : Nat → Nat → Nat

def root (c : Nat) := Nat.shiftRight c 21
def link (c : Nat) := Nat.mod (Nat.shiftRight c 20) 2
def fstKey (c : Nat) := Nat.mod (Nat.shiftRight c 10) 1024
def sndKey (c : Nat) := Nat.mod c 1024

structure Stream9 where
  size : Nat
  words : Nat
  counts : Nat

def Stream9.index (v : Stream9) (d : Dict) (a : Nat) :=
  Nat.mod (Nat.mod (Nat.shiftRight v.words (Nat.mul 24 a)) 16777216) d.size

def side (a p j : Nat) := at9 p (a+j)
def normRoot (p q j : Nat) := at9 p (at8 q j)
def linkAt (k g x y : Nat) := if k == 1 then bit g x y else 0

def matchPair (X Y U V : Nat) :=
  (Nat.beq X U && Nat.beq Y V) || (Nat.beq X V && Nat.beq Y U)

/-- Reject a bad normalization, a wrong bridge bit, or any wrong lane
by routing this tile to the first forbidden count digit. -/
def accepts (s : Shape) (A : Lanes) (D : Dict) (r k g p q c : Nat) :=
  force (root c) fun i =>
  force (gather_9 r g 1 (normRoot p q)) fun M =>
    (i < s.count) &&
    (every r fun a => Nat.beq (byte9 M (normRoot p q a)) (byte (s.mask i) a)) &&
    (Nat.beq (linkAt k g (side r p 0) (side (r+k) p 0)) (link c)) &&
    (Nat.beq (linkAt k g (side (r+k) p 0) (side r p 0)) (link c)) &&
    matchPair (lanes_9 k g M (A i) (side r p)) (lanes_9 k g M (A i) (side (r+k) p))
      (D.vec i (fstKey c)) (D.vec i (sndKey c))

def locate (t : Tiles9 r k) (P : Roots r) (s : Shape) (A : Lanes) (D : Dict)
    (g W U : Nat) (v : Stream9) (j : Nat) :=
  force (get 13 W j) fun w =>
  force (get 10 U j) fun a =>
  force (t.word j) fun p =>
  force (P.word w) fun q =>
  force (D.code (v.index D a)) fun c =>
    if (w < (fact r)) && accepts s A D r k g p q c then a else v.size

def verify9 (t : Tiles9 r k) (P : Roots r) (s : Shape) (A : Lanes) (D : Dict)
    (g W U : Nat) (v : Stream9) :=
  (every 9 fun a => !(edge9 g a a)) &&
  (v.counts < 1 <<< (24*v.size)) &&
  (total t.size (fun j => Nat.shiftLeft 1 (Nat.mul 24 (locate t P s A D g W U v j))) == v.counts)

end Erdos128.Cert9
