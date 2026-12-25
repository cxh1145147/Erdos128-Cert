import Erdos128.Cert.Lookup

namespace Erdos128.Cert9
open Cert

variable {r k : Nat}

/-- A root permutation acts on all rows together, followed by a byte shuffle. -/
def image (r g p : Nat) :=
  force (gather r g 1 (at8 p)) fun M =>
    small r fun i => Nat.shiftLeft (byte M (at8 p i)) (Nat.mul 8 i)

def checkActions {r} (P : Roots r) (s : Shape) (i : Nat) :=
  let active := ((List.range (fact r)).map P.word).filter fun p =>
    force (image r (s.mask i) p) fun a => a == s.mask (s.select a)
  (active == P.autos i) && (P.autos i).all fun p =>
    s.select (image r (s.mask i) p) == i

def basisCheck (P : Roots 7) (A : Lanes) (i : Nat) :=
  ((P.autos i).all fun a => every 7 fun j => at8 a j < 7) &&
  (every 7 fun b => A i (1 <<< b) == packLanes (projectMask 7 (1 <<< b)) (P.autos i)) &&
  every 128 fun m => A i m == small 7 (fun b => Nat.mul (get 1 m b) (A i (1 <<< b)))

end Erdos128.Cert9
