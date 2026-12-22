import Erdos128.Cert.Lanes

namespace Erdos128.Cert
variable {r k : Nat}

/-- Dictionary of 32-bit words and parallel 16-bit multiplicities. -/
structure Stream where
  size : Nat
  words : Nat
  counts : Nat

def bitN (g x y : Nat) := Nat.mod (Nat.shiftRight g (Nat.add (Nat.mul 8 x) y)) 2

def code (i e f a b : Nat) :=
  Nat.add (Nat.shiftLeft i 26)
    (Nat.add (Nat.shiftLeft e 25)
      (Nat.add (Nat.shiftLeft f 24)
        (Nat.add (Nat.shiftLeft a 12) b)))

def ordered (i e f a b : Nat) :=
  if Nat.ble a b then code i e f a b else code i f e b a

def rootMask (r g p d : Nat) :=
  gather r g 1 fun j => at8 p (at8 d j)

def validFast (t : Tiles r k) (P : Roots r) (s : Shape) (g W : Nat) :=
  every t.size fun j => force (t.word j) fun p => force (get 16 W j) fun w =>
    force (P.word (Nat.mod w 1024)) fun d => force (Nat.shiftRight w 10) fun i =>
      (w%1024 < r.factorial) && (i < s.count) &&
      force (rootMask r g p d) fun M =>
        every r fun a => byte M (at8 p (at8 d a)) == byte (s.mask i) a

/-- An untrusted 12-bit hint chooses a slot. A mismatch is charged to
the first out-of-range digit. No nonnegative sum can cancel it. -/
def bucket (V : Stream) (slot c : Nat) :=
  if Nat.beq (Nat.mod (Nat.shiftRight V.words (Nat.mul 32 slot)) 4294967296) c
  then slot else V.size

def location (s : Shape) (V : Stream) (i e f X Y H j : Nat) :=
  force (Nat.mul 16 j) fun z =>
  force (Nat.mod (Nat.mod (Nat.shiftRight X z) 65536) s.modulus) fun a =>
  force (Nat.mod (Nat.mod (Nat.shiftRight Y z) 65536) s.modulus) fun b =>
  force (Nat.mod (Nat.shiftRight H (Nat.mul 12 j)) 4096) fun slot =>
    bucket V slot (ordered i e f a b)

def places (P : Roots r) (s : Shape) (A : Lanes) (V : Stream)
    (k g p w H : Nat) (f : (Nat → Nat) → Nat) :=
  force (Nat.shiftRight w 10) fun i =>
  force (P.word (Nat.mod w 1024)) fun d =>
  force (rootMask r g p d) fun M =>
  force (lanes k g M (A i) (left r p)) fun X =>
  force (lanes k g M (A i) (right r k p)) fun Y =>
    let x := at8 p r
    let y := at8 p (r+k)
    let e := if k == 1 then bitN g x y else 0
    let b := if k == 1 then bitN g y x else 0
    f (location s V i e b X Y H)

def tally (t : Tiles r k) (P : Roots r) (s : Shape) (A : Lanes)
    (g W H : Nat) (V : Stream) :=
  total t.size fun z =>
    force (t.word z) fun p => force (get 16 W z) fun w =>
    force (Nat.shiftRight H (get 20 H z)) fun slots =>
    places P s A V k g p w slots fun loc =>
      total (P.autos (Nat.shiftRight w 10)).length fun j =>
        Nat.shiftLeft 1 (Nat.mul 16 (loc j))

def verify (t : Tiles r k) (P : Roots r) (s : Shape) (A : Lanes)
    (g W H : Nat) (V : Stream) :=
  (every 8 fun v => !(adj g v v)) &&
  validFast t P s g W && (V.counts < 1 <<< (16*V.size)) &&
  (tally t P s A g W H V == V.counts)

end Erdos128.Cert
