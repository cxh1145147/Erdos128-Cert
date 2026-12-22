import Erdos128.Cert.Compute
namespace Erdos128.Cert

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

theorem unsignedRow_eq (digit : Nat → Nat) (N U B : Nat) (L : List Nat) :
    unsignedRow digit N U B L =
      ((B:Int)*N + (L.map fun x => ((digit x:Int)-U) * ((x:Int) - (U:Int)*N)).sum).toNat := by
  have a (x y : Nat) : Nat.add x y = x+y := rfl
  have m (x y : Nat) : Nat.mul x y = x*y := rfl
  have sub (x y : Nat) : Nat.sub x y = ((x:Int)-y).toNat := by
    change x-y = _
    omega
  simp only [unsignedRow,sub,a,m]
  apply congrArg Int.toNat
  induction L with
  | nil => simp [naturalSum,mul_comm]
  | cons x L ih =>
    simp only [naturalSum,a,List.length_cons,List.map_cons,List.sum_cons,id_eq] at *
    push_cast at *
    linear_combination ih

def fastRow (d : Nat) (L : List Nat) (i : Nat) :=
  unsignedRow (fun x => Nat.mod (Nat.shiftRight x (Nat.mul 128 i))
    340282366920938463463374607431768211456) (ones d) 1099511627776 1267650600228229401496703205376 L

theorem fastRow_eq (d : Nat) (L : List Nat) (i : Nat) :
    fastRow d L i = row d L i := by
  rw [fastRow,unsignedRow_eq]
  rfl

def Block.fastOK (b : Block) (k : Nat) : Bool :=
  (0 < b.dim) && factorsOK b.dim b.factors &&
  every b.dim (fun i => b.mat i == fastRow b.dim b.factors i) &&
  (b.cuts.all fun c => (0 < c.l) && (0 < c.i) && (0 < c.j)) &&
  ((k == 1) || (b.lower == 0 && b.upper == 0 && b.cuts.isEmpty))

def Test.fastOK {r k} (T : Test r k) :=
  (0 < T.shape.count) && every T.shape.count (fun i => (T.blocks i).fastOK k)

theorem Test.ok_of_fast {r k} (T : Test r k) (h : T.fastOK = true) : T.ok = true := by
  simpa only [Test.fastOK,Block.fastOK,fastRow_eq,Test.ok,Block.ok] using h

end Erdos128.Cert
