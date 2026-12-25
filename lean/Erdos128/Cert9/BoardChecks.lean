import Erdos128.Cert.Reps
import Erdos128.Cert.Lookup

namespace Erdos128.Cert9
open Cert

variable {r k : Nat}

def bit (g i j : Nat) := Nat.mod (Nat.shiftRight g (Nat.add (Nat.mul 9 i) j)) 2
def edge9 (g i j : Nat) := decide (bit g i j = 1)

def at9 (p i : Nat) := Nat.mod (Nat.mod (Nat.shiftRight p (Nat.mul 4 i)) 16) 9

def perm9OK (n p : Nat) := every n fun i =>
  (at9 p i < n) && (at9 (p >>> 36) (at9 p i) == i)

noncomputable def extension (graphs : Nat → Nat) (i s w : Nat) : Bool :=
  let j := w >>> 72
  !(independent 8 (cat8.graph i) s) || ((j < 1897) && perm9OK 9 w &&
    every 9 fun a => every 9 fun b =>
      extend (cat8.graph i) s (at9 w a) (at9 w b) == edge9 (graphs j) a b)

noncomputable def deletion (g j w : Nat) :=
  (w >>> 72 < 410) && perm9OK 9 w && (at9 w 0 == j) &&
    every 8 fun a => every 8 fun b =>
      edge9 g (at9 w (a+1)) (at9 w (b+1)) == adj (cat8.graph (w >>> 72)) a b

end Erdos128.Cert9
