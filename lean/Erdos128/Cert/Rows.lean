import Erdos128.Cert.Arithmetic
import Erdos128.Cert.Compute
namespace Erdos128.Cert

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

theorem fastRow_eq (d : Nat) (L : List Nat) (i : Nat) :
    fastRow d L i = row d L i := by
  rw [fastRow,unsignedRow_eq]
  rfl

theorem Test.ok_of_fast {r k} (T : Test r k) (h : T.fastOK = true) : T.ok = true := by
  simpa only [Test.fastOK,Block.fastOK,fastRow_eq,Test.ok,Block.ok] using h

end Erdos128.Cert
