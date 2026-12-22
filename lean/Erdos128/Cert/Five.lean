import Erdos128.Cert.Data228

/-! Independent audit of the lift of [5, 28, 1167, 56] to six roots.
For each six-vertex root graph, compare the full lists of signed functions
on all admissible neighborhoods, with multiplicities. This implies equality
for every pair of free neighborhoods and either value of their edge bit. -/
namespace Erdos128.Cert.Five
set_option maxHeartbeats 1000000000
set_option maxRecDepth 30000
set_option Elab.async false

/-- The 10-bit upper triangle is in lexicographic order. -/
def g5 := 4311876632
theorem graph28 :
    [adj g5 0 1, adj g5 0 2, adj g5 0 3, adj g5 0 4, adj g5 1 2,
     adj g5 1 3, adj g5 1 4, adj g5 2 3, adj g5 2 4, adj g5 3 4].foldr
      (fun b x => b.toNat + 2*x) 0 = 28 := by decide +kernel

def neighborhoods (n g : Nat) :=
  (List.range (2^n)).filter (independent n g)

def project (r p x : Nat) :=
  total r fun j => ((x >>> at8 p j) % 2) <<< j

def matchesFive (g p : Nat) :=
  every 5 fun j => every 5 fun k => adj g (at8 p j) (at8 p k) == adj g5 j k

def signedFive (p x : Nat) : Int :=
  if (1167 : Nat).testBit ((neighborhoods 5 g5).idxOf (project 5 p x)) then 1 else -1

/-- The weight of the five-root cut is 68 at D = 10^6. One multiplicity
unit below is 5712 after clearing the density and permutation factors. -/
theorem units : 68 * 40320 * 25 = 1000 * (12 * 5712) ∧ (56 : ℚ)/1000 = 7/125 := by norm_num

def direct (i : Nat) : List (List Int) :=
  let g := sh6.mask i
  let orders := ((List.range 720).map rt6.word).filter (matchesFive g)
  orders.flatMap fun p =>
    List.replicate 12 ((neighborhoods 6 g).map (signedFive p))

def part (i : Nat) :=
  ((test228_6.blocks i).cuts).filter fun c => c.l == 1 && c.i == 7 && c.j == 125

def lifted (i : Nat) : List (List Int) :=
  let b := test228_6.blocks i
  (rt6.autos i).flatMap fun a =>
    (part i).flatMap fun c =>
      List.replicate (c.weight / 5712) ((neighborhoods 6 (sh6.mask i)).map fun x =>
        c.z (b.ix (project 6 a x)))

theorem transport :
    ∀ i : Fin 38, ((part i).all fun c => c.weight % 5712 == 0) = true ∧
      (lifted i).Perm (direct i) := by decide +kernel

end Erdos128.Cert.Five
