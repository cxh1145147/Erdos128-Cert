import Erdos128.Cert.Structures

namespace Erdos128.Cert

variable {r k : Nat}

/-- Sum a small fixed number of natural numbers without building a list. -/
def small (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | 1 => Nat.add 0 (f 0)
  | 2 => Nat.add (Nat.add 0 (f 0)) (f 1)
  | 3 => Nat.add (Nat.add (Nat.add 0 (f 0)) (f 1)) (f 2)
  | 4 => Nat.add (Nat.add (Nat.add (Nat.add 0 (f 0)) (f 1)) (f 2)) (f 3)
  | 6 => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (f 0)) (f 1))
      (f 2)) (f 3)) (f 4)) (f 5)
  | 7 => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (f 0)) (f 1))
      (f 2)) (f 3)) (f 4)) (f 5)) (f 6)
  | _ => total n f

def force {A : Type} (n : Nat) (f : Nat → A) : A :=
  Nat.casesOn (motive := fun _ => A) (Nat.add n 1) (f 0) f

/-- Gather a column into one bit of each of the eight row bytes. -/
def column (g x j : Nat) :=
  Nat.shiftLeft (Nat.land (Nat.shiftRight g x) 72340172838076673) j

/-- With scale 1 we concatenate adjacency bits, with scale 0 we add degrees. -/
def gather (n g scale : Nat) (x : Nat → Nat) :=
  small n fun j => column g (x j) (Nat.mul scale j)

/-- One 16-bit lane per automorphism, in the order certified by Roots.check.
A table is indexed by the root graph, adjacency mask and internal degree. -/
abbrev Lanes := Nat → Nat → Nat

def projectMask (r m a : Nat) :=
  small r fun j => Nat.shiftLeft (Nat.mod (Nat.shiftRight m (at8 a j)) 2) j

def laneKey (r k : Nat) (s : Shape) (m d a : Nat) :=
  Nat.mod (Nat.shiftRight s.key (Nat.mul 12 (Nat.add (Nat.mul (projectMask r m a) k) d))) 4096

def packLanes (f : Nat → Nat) (L : List Nat) : Nat :=
  L.foldr (fun a t => Nat.add (f a) (Nat.shiftLeft t 16)) 0

def laneCheck (P : Roots r) (s : Shape) (k : Nat) (A : Lanes) (i : Nat) :=
  ((P.autos i).all fun a => every r fun j => at8 a j < r) &&
  every (2^r) fun m => every k fun d =>
    A i (m*k+d) == packLanes (laneKey r k s m d) (P.autos i)

def LaneSpec (P : Roots r) (s : Shape) (k : Nat) (A : Lanes) : Prop :=
  ∀ i : Fin s.count, laneCheck P s k A i = true

def byte (u j : Nat) := Nat.mod (Nat.shiftRight u (Nat.mul 8 j)) 256

/-- Evaluate all automorphisms together. The degrees, like the root masks,
are gathered for all vertices at once. -/
def lanes (k g M : Nat) (A : Nat → Nat) (x : Nat → Nat) :=
  force (gather k g 0 x) fun D =>
    small k fun j => force (x j) fun v =>
      A (Nat.add (Nat.mul (byte M v) k) (byte D v))

def left (r p i : Nat) := at8 p (r+i)
def right (r k p i : Nat) := at8 p (r+k+i)

end Erdos128.Cert
