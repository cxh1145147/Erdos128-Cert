import Erdos128.Cert.Read

namespace Erdos128.Cert
set_option maxHeartbeats 2500000

/- Expand the cut in the translated levels A = a+l, B = b+l. At
42*h ≥ 8000, the positive and negative parts use only natural numbers.
Subtraction is delayed until after adding the biased Gram digit. -/
def level (c : Cut) (x : Nat) :=
  Nat.mod (Nat.mod (Nat.shiftRight c.pattern (Nat.mul 5 x)) 32) (Nat.add (Nat.mul 2 c.l) 1)

def gain (c : Cut) (h e x y : Nat) :=
  let K := Nat.sub (Nat.mul 42 h) 8000
  let u := Nat.mul (Nat.add c.i c.j) c.l
  let t := Nat.mul c.i c.j
  let A := level c x
  let B := level c y
  Nat.mul c.weight (Nat.add (Nat.mul (Nat.mul K u) u)
    (Nat.mul (Nat.add (Nat.mul (Nat.mul 42000 t) e) (Nat.mul (Nat.mul K c.j) c.j)) (Nat.mul A B)))

def loss (c : Cut) (h x y : Nat) :=
  let K := Nat.sub (Nat.mul 42 h) 8000
  let u := Nat.mul (Nat.add c.i c.j) c.l
  let t := Nat.mul c.i c.j
  let A := level c x
  let B := level c y
  Nat.mul c.weight (Nat.add (Nat.mul (Nat.mul 8000 t) (Nat.mul A B))
    (Nat.mul (Nat.mul (Nat.mul K c.j) u) (Nat.add A B)))

def foldNat (f : Cut → Nat) : List Cut → Nat
  | [] => 0
  | c::cs => Nat.add (f c) (foldNat f cs)

def offsetPos (B : Block) (h e x y : Nat) :=
  Nat.add (Nat.add (Nat.mul B.lower (Nat.mul 1000 e)) (Nat.mul B.upper h))
    (foldNat (fun c => gain c h e x y) B.cuts)

def offsetNeg (B : Block) (l h e x y : Nat) :=
  Nat.add (Nat.add (Nat.mul B.upper (Nat.mul 1000 e)) (Nat.mul B.lower l))
    (foldNat (fun c => loss c h x y) B.cuts)

def item6 {r k} (T : Test r k) (l h c : Nat) : Nat :=
  if (Nat.beq (eOf c) (fOf c) && Nat.ble 8000 (Nat.mul 42 h)) then
    force (Nat.mod (indexOf c) T.shape.count) fun i =>
    let B := T.blocks i
    force (Nat.mod (Nat.mod (Nat.shiftRight B.index (Nat.mul 8 (aOf c))) 256) B.dim) fun x =>
    force (Nat.mod (Nat.mod (Nat.shiftRight B.index (Nat.mul 8 (bOf c))) 256) B.dim) fun y =>
    force (eOf c) fun e =>
      let digit := Nat.mod (Nat.shiftRight (B.mat x) (Nat.mul 128 y)) 340282366920938463463374607431768211456
      Nat.mul 2 (Nat.sub (Nat.add digit (offsetPos B h e x y)) (offsetNeg B l h e x y))
  else (entry T l h c + 2*bias).toNat

lemma mulN (x y : Nat) : Nat.mul x y = x*y := rfl
lemma subN (x y : Nat) : Nat.sub x y = x-y := rfl

lemma cut_parts (c : Cut) (h e x y : Nat) (hh : 8000 ≤ 42*h) :
    (gain c h e x y : Int) - loss c h x y = c.eval h e x y := by
  have Z (v) : c.z v = (level c v : Int) - c.l := rfl
  simp only [gain,loss,Cut.eval,Z,mulN,subN,addN,Nat.cast_add,Nat.cast_mul,
    Nat.cast_sub hh,Nat.cast_ofNat]
  ring

lemma offset_parts (B : Block) (l h e x y : Nat) (hh : 8000 ≤ 42*h) :
    B.lin l h e x y = (offsetPos B h e x y : Int) - offsetNeg B l h e x y := by
  have E (cs : List Cut) : (cs.map (fun c => c.eval h e x y)).sum =
      (foldNat (fun c => gain c h e x y) cs : Int) - foldNat (fun c => loss c h x y) cs := by
    induction cs with
    | nil => simp [foldNat]
    | cons c cs ih =>
      rw [List.map_cons,List.sum_cons,ih,← cut_parts c h e x y hh]
      simp only [foldNat,addN,Nat.cast_add]
      ring
  simp only [Block.lin,E,offsetPos,offsetNeg,addN,mulN,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- Natural subtraction has the same upward truncation as the direct
integer computation, even for an arbitrary out-of-range candidate. -/
lemma item6_eq {r k} (T : Test r k) (l h c : Nat) :
    item6 T l h c = (entry T l h c + 2*bias).toNat := by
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
    change 2 * (d + offsetPos B h e x y - offsetNeg B l h e x y) =
      (2 * ((d : Int) - bias + B.lin l h (fOf c) x y) + 2*bias).toNat
    rw [offset_parts _ _ _ _ _ _ H.2]
    unfold e
    omega
  · rfl

end Erdos128.Cert
