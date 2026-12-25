import Erdos128.Cert.Coverage
import Erdos128.Cert.Sampling

/-! Public graph interfaces for the bit-matrix and unnormalized sum theorems.
The numerical argument uses their unnormalized forms directly. -/

namespace Erdos128.Cert
open SimpleGraph Equiv Finset
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

noncomputable def repEdge (i : Fin 410) (x y : Fin 8) := adj (cat8.graph i) x y

private theorem graph_laws : ∀ (i : Fin 410) (x y : Fin 8), repEdge i x y = true →
    x ≠ y ∧ repEdge i y x = true ∧
    (get 8 (cat8.graph i) x &&& get 8 (cat8.graph i) y) = 0 := by
  decide +kernel

def rep8 (i : Fin 410) : SimpleGraph (Fin 8) where
  Adj x y := repEdge i x y = true
  symm := ⟨fun x y h => (graph_laws i x y h).2.1⟩
  loopless := ⟨fun x h => (graph_laws i x x h).1 rfl⟩

theorem rep8_free (i : Fin 410) : (rep8 i).CliqueFree 3 := by
  rw [cliqueFree_iff_isEmpty_copy_top_fin]
  constructor
  intro p
  have h (x y : Fin 3) (hne : x ≠ y) : repEdge i (p x) (p y) = true := p.toHom.map_adj hne
  have hx := (graph_laws i _ _ (h 0 1 (by decide))).2.2
  have e := congrArg (fun n : Nat => n.testBit (p 2)) hx
  simp only [Nat.testBit_and,row_bit,Nat.zero_testBit] at e
  exact Bool.noConfusion ((Bool.and_eq_true_iff.mpr
    ⟨h 0 2 (by decide),h 1 2 (by decide)⟩).symm.trans e)

theorem classify (G : SimpleGraph (Fin 8)) (ht : G.CliqueFree 3) :
    ∃ i : Fin 410, Nonempty (G ≃g rep8 i) := by
  obtain ⟨i,e,h⟩ := cover8 G ht
  let p : rep8 ⟨i,i.isLt⟩ ≃g G := ⟨e, fun {_ _} => h _ _⟩
  exact ⟨_,⟨p.symm⟩⟩

theorem classify_comap {V : Type} {G : SimpleGraph V} (ht : G.CliqueFree 3)
    (f : Fin 8 → V) : ∃ i : Fin 410, Nonempty (G.comap f ≃g rep8 i) :=
  classify _ (pullback_free f ht)

/-- The normalized averaging formula for an arbitrary rational statistic. -/
theorem average {V : Type} [Fintype V] (G : SimpleGraph V)
    (F : SimpleGraph (Fin 8) → ℚ) :
    (∑ f : Fin 8 → V, F (G.comap f)) =
      (1 / (Nat.factorial 8 : ℚ)) *
        ∑ f : Fin 8 → V, ∑ p : Perm (Fin 8), F ((G.comap f).comap p) := by
  have H (p : Perm (Fin 8)) :
      (∑ f : Fin 8 → V, F ((G.comap f).comap p)) = ∑ f : Fin 8 → V, F (G.comap f) :=
    Fintype.sum_equiv (p.symm.arrowCongr (Equiv.refl V)) _ _ fun _ => rfl
  rw [sum_comm]
  simp only [H,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  norm_num [Nat.factorial]
  ring

end Erdos128.Cert
