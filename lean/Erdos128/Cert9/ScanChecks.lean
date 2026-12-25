import Erdos128.Cert9.MatrixChecks
import Erdos128.Cert9.StreamChecks

namespace Erdos128.Cert9
open Cert

variable {r k : Nat}

/-- A second bias is removed once per tile, after summing the
stabilizer lanes. The check is an equality of unbounded naturals. -/
def baseShift : Nat := 85070591730234615865843651857942052864

def slotSum (t : Family r k) (D : Dict) (c n : Nat) :=
  force (root c) fun i =>
  force (link c) fun e =>
  force (D.vec i (fstKey c)) fun X =>
  force (D.vec i (sndKey c)) fun Y =>
    total n fun j =>
      force (Nat.mul 16 j) fun z =>
        (t.block i).lookup k e
          (Nat.mod (Nat.mod (Nat.shiftRight X z) 65536) t.shape.modulus)
          (Nat.mod (Nat.mod (Nat.shiftRight Y z) 65536) t.shape.modulus)

def slotOK (P : Roots r) (t : Family r k) (D : Dict) (m : Nat → Nat) (a : Nat) :=
  force (D.code a) fun c => force (P.autos (root c)).length fun n =>
    Nat.beq (Nat.add (m a) (Nat.mul n 5192296858534827628530496329220096))
      (Nat.add (slotSum t D c n) baseShift)

def Cache (P : Roots r) (t : Family r k) (D : Dict) (m : Nat → Nat) :=
  0 < D.size ∧ Segment (fun a => slotOK P t D m a = true) 0 D.size

def tally9 (D : Dict) (m : Nat → Nat) (v : Stream9) :=
  total v.size fun j => Nat.mul (Nat.mod (Nat.shiftRight v.counts (Nat.mul 24 j)) 16777216)
    (force (v.index D j) m)

/-- The verified tile count pays for the bias without a second histogram scan. -/
def score9 (D : Dict) (m : Nat → Nat) (v : Stream9) (mass : Nat) : Int :=
  (tally9 D m v : Int) - (baseShift : Int) * mass

end Erdos128.Cert9
