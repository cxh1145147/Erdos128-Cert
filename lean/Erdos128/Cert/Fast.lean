import Erdos128.Cert.Read

namespace Erdos128.Cert
set_option maxHeartbeats 2500000

lemma mulN (x y : Nat) : Nat.mul x y = x*y := rfl
lemma subN (x y : Nat) : Nat.sub x y = x-y := rfl

lemma cut_parts (c : Cut) (num den h e x y : Nat) (hh : 8000*num ≤ den*h) :
    (gain c num den h e x y : Int) - loss c num den h x y = c.eval num den h e x y := by
  have Z (v) : c.z v = (level c v : Int) - c.l := rfl
  simp only [gain,loss,Cut.eval,Z,mulN,subN,addN,Nat.cast_add,Nat.cast_mul,
    Nat.cast_sub hh,Nat.cast_ofNat]
  ring

lemma offset_parts (B : Block) (num den l h e x y : Nat) (hh : 8000*num ≤ den*h) :
    B.lin num den l h e x y = (offsetPos B num den h e x y : Int) - offsetNeg B num den l h e x y := by
  have E (cs : List Cut) : (cs.map (fun c => c.eval num den h e x y)).sum =
      (foldNat (fun c => gain c num den h e x y) cs : Int) - foldNat (fun c => loss c num den h x y) cs := by
    induction cs with
    | nil => simp [foldNat]
    | cons c cs ih =>
      rw [List.map_cons,List.sum_cons,ih,← cut_parts c num den h e x y hh]
      simp only [foldNat,addN,Nat.cast_add]
      ring
  simp only [Block.lin,E,offsetPos,offsetNeg,addN,mulN,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- Natural subtraction has the same upward truncation as the direct
integer computation, even for an arbitrary out-of-range candidate. -/
lemma item6_eq {r k} (T : Test r k) (num den l h c : Nat) :
    item6 T num den l h c = (entry T num den l h c + 2*bias).toNat := by
  unfold item6
  split
  · rename_i H
    simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,mulN] at H
    let B := T.blocks (indexOf c % T.shape.count)
    let x := B.ix (aOf c)
    let y := B.ix (bOf c)
    let e := fOf c
    let d := get 128 (B.mat x) y
    simp only [entry,force_eq,beq_iff_eq,H.1,ite_true]
    change 2 * (d + offsetPos B num den h e x y - offsetNeg B num den l h e x y) =
      (2 * ((d : Int) - bias + B.lin num den l h (fOf c) x y) + 2*bias).toNat
    rw [offset_parts B num den l h e x y H.2]
    unfold e
    omega
  · rfl

end Erdos128.Cert
