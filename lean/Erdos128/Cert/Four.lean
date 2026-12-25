import Erdos128.Cert.Reps
import Erdos128.Cert.Tables
import Erdos128.Cert.Arithmetic

namespace Erdos128.Cert

noncomputable section

structure Four where
  zero : Nat → Block
  two : Nat → Block
  four : Nat → Block
  six : Nat → Block

def Four.t0 (C : Four) : Test 0 4 := ⟨sh0,C.zero⟩
def Four.t2 (C : Four) : Test 2 3 := ⟨sh2,C.two⟩
def Four.t4 (C : Four) : Test 4 2 := ⟨sh4,C.four⟩
def Four.t6 (C : Four) : Test 6 1 := ⟨sh6,C.six⟩
def Four.Valid (C : Four) := C.t0.ok = true ∧ C.t2.ok = true ∧ C.t4.ok = true ∧ C.t6.ok = true

def inspect (C : Four) (num den l h : Nat) (v0 v2 v4 v6 : Stream) :=
  decide (576*estimate C.t0 num den l h v0 + 36*estimate C.t2 num den l h v2 +
    4*estimate C.t4 num den l h v4 + estimate C.t6 num den l h v6 < 0)

def check8 (C : Four) (num den l h : Nat) (v0 v2 v4 v6 : Stream) (z : Int) :=
  decide (576*estimate C.t0 num den l h v0 + 36*estimate C.t2 num den l h v2 +
    4*estimate C.t4 num den l h v4 + estimate C.t6 num den l h v6 ≤ z)

def Four.FastValid (C : Four) :=
  C.t0.fastOK = true ∧ C.t2.fastOK = true ∧ C.t4.fastOK = true ∧ C.t6.fastOK = true

/-- The four verified streams and the Boolean result for one host. -/
def Checked8 (test : Nat → Stream → Stream → Stream → Stream → Bool) (i : Nat) : Prop :=
  ∃ v0 v2 v4 v6,
    (∃ w u, verify tl0 rt0 sh0 lanes0 (cat8.graph i) w u v0 = true) ∧
    (∃ w u, verify tl2 rt2 sh2 lanes2 (cat8.graph i) w u v2 = true) ∧
    (∃ w u, verify tl4 rt4 sh4 lanes4 (cat8.graph i) w u v4 = true) ∧
    (∃ w u, verify tl6 rt6 sh6 lanes6 (cat8.graph i) w u v6 = true) ∧
    test i v0 v2 v4 v6 = true

end
end Erdos128.Cert
