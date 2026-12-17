import Pub49Lower
import Mathlib.Data.Nat.Log
open Finset
noncomputable section
namespace Pub49

/-- Integer version of the cost, using rounded-up logarithms. -/
def cost (n r : ℕ) :=
  let b := n * (1 + Nat.log 2 (2*r))
  r * b * (1 + Nat.log 2 (2*b)) * (1 + Nat.log 2 (1 + Nat.log 2 (4*b)))

lemma cost_ge (n r : ℕ) : r * n ≤ cost n r := by
  have a (x y : ℕ) : x ≤ x * (1+y) := by rw [mul_add,mul_one]; omega
  unfold cost
  exact (Nat.mul_le_mul_left _ (a _ _)).trans ((a _ _).trans (a _ _))

abbrev Input (n : ℕ) := Cube (Fin n)
abbrev Row {n : ℕ} (J : Finset (Input n)) := {x // x ∈ J}
def readRow {n : ℕ} (J : Finset (Input n)) (x : Row J) : Input n := x.val

/-- External, standard circuit-synthesis input. It has no target function,
    XOR expansion, random restriction, proof variables or size lower bound.
    The addresses and the control/dummy words need only *separate* r-wise
    uniformity. -/
def HashCircuits (c : ℕ) : Prop :=
  ∀ n r : ℕ, 1 ≤ n → 65536 ≤ r → ∀ J : Finset (Input n),
  ∃ m seedBits : ℕ, 64*r ≤ m ∧ m ≤ 128*r ∧
  ∃ (a : Input seedBits → Addr (Row J) (Fin (16*(n+1))) (Fin m))
    (z : Input seedBits → Row J → Noise (Fin (16*(n+1))))
    (G : Generator (readRow J) a z), G.cost ≤ c * cost n r ∧
      (∀ hm : 0 < m, letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩; UniformRows r a) ∧
      IndependentTo r z

/-- Theorem 1 with the standard generator as an explicit external premise.
    Rows are an arbitrary subset. In particular J can be the full cube. -/
theorem theorem_one {c : ℕ} (external : HashCircuits c) (n r g : ℕ)
    (hn : 1 ≤ n) (hr : 65536 ≤ r) (size : (c+17000)*cost n r ≤ g)
    (J : Finset (Input n)) (f : Input n → Bool) :
    Hard (readRow J) (fun x => f x.val) g r := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨m,t,lower,upper,a,z,G,hg,law,coins⟩ := external n r hn hr J
  have hm : 0 < m := by omega
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hx : Fintype.card (Row J) ≤ 2^n := by
    have a := Fintype.card_le_of_injective (fun x : Row J => x.val) Subtype.val_injective
    simpa [Input,Cube,Fintype.card_fun] using a
  have b : G.cost + 8500*(n+1)*r ≤ g := by
    rw [add_mul] at size
    nlinarith [cost_ge n r,Nat.mul_le_mul_left r hn]
  have t0 : Hard (readRow J) (fun x => f x.val) g r := all_tables_linear (readRow J) a z G (law hm) coins hx (Fintype.card_fin _) (by simpa using lower)
      (by simpa using upper) hr b (fun x => f x.val)
  exact @t0
end Pub49
