import Pub49Generator
import Pub49Sources
open Finset
noncomputable section
namespace Pub49
set_option linter.unusedSectionVars false
variable {N X K B S : Type} [Fintype K] [DecidableEq K] [Nonempty B] [Fintype B] [DecidableEq B]
  [Fintype S] [Nonempty S] [DecidableEq X]
variable {E : Env N X K B S}

variable [Fintype X] [DecidableEq N] [Nonempty N]
  {n r g : ℕ} {P Q : Type} [Fintype P] [Fintype Q]

/-- Every gate number below g has two ports. There is one description for
    all rows. Only the listed rows appear in the Boolean function algebra. -/
def Hard (input : X → N → Bool) (f : X → Bool) (g r : ℕ) : Prop :=
  ∀ {P Q : Type} [Fintype P] [Fintype Q] (ps : P → Fn (Var N X g)),
    (∀ i, Equation input f g (ps i)) →
    ∀ p : Refutation ps Q, 2^(r/1024) < p.size^32

theorem tape_bound (law : UniformRows r E.hash) (coins : IndependentTo r E.noise)
    (hx : Fintype.card X ≤ 2^n) (hd : Fintype.card K = 16*(n+1))
    (room : 64*r ≤ Fintype.card B) (hr : 65536 ≤ r)
    (A : Tape E) (last : ∀ i : Fin A.len, i.val + 1 = A.len → A.out i.val = answer E) :
    Hard E.input E.target A.len r := by
  let t : Net A := fun i => Classical.choice (node_exists A i)
  intro P Q _ _ ps he p
  exact size_bound law.law coins hx hd room hr (v := install t) (every_wire t)
    E.target ps (fun s i => every_equation t last (he i) s) p

/-- PUB49, Theorem 1, finite form. The only circuit provided as input is an
    ordinary r-wise word generator, independent of f and of the refutation.
    The generator and both guarded parity circuits are charged to g. -/
theorem all_tables (input : X → N → Bool) (a : S → Addr X K B) (z : S → X → Noise K)
    (G : Generator input a z) (law : UniformRows r a) (coins : IndependentTo r z)
    (hx : Fintype.card X ≤ 2^n) (hd : Fintype.card K = 16*(n+1))
    (room : 64*r ≤ Fintype.card B) (hr : 65536 ≤ r)
    (budget : G.cost + 2 * (Fintype.card K * (2*Fintype.card B + 7) + 1) + 1 ≤ g) :
    ∀ f : X → Bool, Hard input f g r := by
  intro f
  let E : Env N X K B S := ⟨input,a,z,f⟩
  obtain ⟨A,c,h⟩ := compile (E := E) G
  have ne : (univ : Finset K).Nonempty := card_pos.mp (by rw [card_univ,hd];omega)
  obtain ⟨M,u,v⟩ := guards h ne
  have le := u.size
  unfold extra at le
  obtain ⟨Z,e,q⟩ := finish v (g - (M.len+1))
  have l : Z.len = g := by omega
  have t : Hard E.input E.target Z.len r := tape_bound law coins hx hd room hr Z (by
    intro i hi
    rw [show i.val = M.len + (g - (M.len+1)) by omega]
    exact q)
  rw [l] at t
  exact @t

/-- A convenient bound avoiding the power of two rounding for m. -/
theorem all_tables_linear (input : X → N → Bool) (a : S → Addr X K B)
    (z : S → X → Noise K) (G : Generator input a z)
    (law : UniformRows r a) (coins : IndependentTo r z)
    (hx : Fintype.card X ≤ 2^n) (hd : Fintype.card K = 16*(n+1))
    (room : 64*r ≤ Fintype.card B) (rounding : Fintype.card B ≤ 128*r) (hr : 65536 ≤ r)
    (budget : G.cost + 8500 * (n+1) * r ≤ g) :
    ∀ f : X → Bool, Hard input f g r := by
  refine all_tables input a z G law coins hx hd room hr ?_
  rw [hd]
  nlinarith [Nat.mul_le_mul_left (n+1) rounding,Nat.mul_le_mul_left (n+1) hr]
end Pub49
