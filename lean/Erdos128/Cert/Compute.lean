import Erdos128.Cert.Roots
namespace Erdos128.Cert

variable {r k : Nat}

def normalize (P : Roots r) (_s : Shape) (p w : Nat) (j : Nat) :=
  at8 p (at8 (P.word (w%1024)) j)

def goodOrder (P : Roots r) (s : Shape) (g p w : Nat) :=
  let i := w >>> 10
  let u := normalize P s p w
  (w%1024 < r.factorial) && (i < s.count) && every r fun a => every r fun b =>
    adj g (u a) (u b) == adj (s.mask i) a b

def left (r p i : Nat) := at8 p (r+i)
def right (r k p i : Nat) := at8 p (r+k+i)

def half (P : Roots r) (T : Test r k) (num den l h g p w : Nat) (x y : Nat → Nat) : Int :=
  let i := w >>> 10
  let u := normalize P T.shape p w
  ((P.autos i).map fun a =>
    (T.blocks i).value num den l h (bridge k g x y)
      (cell r k g T.shape (u ∘ at8 a) x) (cell r k g T.shape (u ∘ at8 a) y)).sum

def run (P : Roots r) (T : Test r k) (num den l h g p w : Nat) : Int :=
  half P T num den l h g p w (left r p) (right r k p) +
  half P T num den l h g p w (right r k p) (left r p)

def validOrder (t : Tiles r k) (P : Roots r) (s : Shape) (g W : Nat) :=
  every t.size fun i => goodOrder P s g (t.word i) (get 16 W i)

def score (t : Tiles r k) (P : Roots r) (T : Test r k) (num den l h g W : Nat) : Int :=
  ((List.range t.size).map fun i => run P T num den l h g (t.word i) (get 16 W i)).sum

end Erdos128.Cert
