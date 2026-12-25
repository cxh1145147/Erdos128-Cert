import Init

namespace Erdos128.Cert

variable {r k : Nat}

/-- Same recursion as Nat.factorial, available to the kernel without Mathlib. -/
def fact : Nat → Nat
  | 0 => 1
  | Nat.succ n => Nat.succ n * fact n

def get (w x i : Nat) := (x >>> (w*i)) % (1 <<< w)
def adj (g i j : Nat) := decide (Nat.mod (Nat.shiftRight g (Nat.add (Nat.mul 8 i) j)) 2 = 1)
def at8 (p i : Nat) := Nat.mod (Nat.shiftRight p (Nat.mul 3 i)) 8
def every (n : Nat) (f : Nat → Bool) := (List.range n).all f

theorem all_at {n f} (h : every n f = true) (i : Fin n) : f i = true :=
  List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt)

def permOK (n p : Nat) := every n fun i =>
  (at8 p i < n) && (at8 (p >>> 24) (at8 p i) == i)

/-- All masks in a catalogue use 8-bit rows, including at smaller orders. -/
structure Catalogue where
  size : Nat
  graph : Nat → Nat

def independent (n g s : Nat) := every n fun i =>
  !(s.testBit i) || (get 8 g i &&& s == 0)

def extend (g s : Nat) : Nat → Nat → Bool
  | 0, 0 => false
  | i+1, 0 => s.testBit i
  | 0, j+1 => s.testBit j
  | i+1, j+1 => adj g i j

def checkExt (n : Nat) (c d : Catalogue) (w : Nat → Nat → Nat) (i s : Nat) : Bool :=
  let g := c.graph i
  let p := w i s
  let j := p >>> 48
  !(independent n g s) || ((j < d.size) && permOK (n+1) p &&
    every (n+1) fun a => every (n+1) fun b =>
      extend g s (at8 p a) (at8 p b) == adj (d.graph j) a b)

def Segment (p : Nat → Prop) (a b : Nat) := ∀ i, a ≤ i → i < b → p i

theorem single {p : Nat → Prop} {i : Nat} (h : p i) : Segment p i (i+1) := by
  intro j h1 h2
  rwa [show j = i by omega]

theorem join {p : Nat → Prop} {a b c : Nat} (h : Segment p a b) (g : Segment p b c) :
    Segment p a c := by
  intro j h1 h2
  rcases Nat.lt_or_ge j b with hj | hj
  · exact h j h1 hj
  · exact g j hj h2

theorem interval {f : Nat → Bool} {a b : Nat}
    (hf : every (b-a) (fun j => f (a+j)) = true) :
    Segment (fun j => f j = true) a b := by
  intro j hj he
  simpa only [Nat.add_sub_of_le hj] using all_at hf ⟨j-a,by omega⟩

end Erdos128.Cert
