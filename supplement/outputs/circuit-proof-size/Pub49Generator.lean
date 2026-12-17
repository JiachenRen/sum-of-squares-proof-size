import Pub49Guard
open Finset
noncomputable section
namespace Pub49
set_option linter.unusedSectionVars false
variable {N X K B S : Type} [Fintype K] [DecidableEq K] [Nonempty B] [Fintype B] [DecidableEq B]
  [Fintype S] [Nonempty S] [DecidableEq X]
variable {E : Env N X K B S}


/-- Ordinary r-wise independence of the output words, in expectation form. -/
def UniformRows [Fintype X] (r : ℕ) (a : S → Addr X K B) :=
  ∀ J : Finset X, J.card ≤ r → ∀ g : Addr X K B → ℝ,
    (∀ u v, (∀ q ∈ J ×ˢ (univ : Finset K), u q = v q) → g u = g v) →
    mean (fun s => g (a s)) = mean g

lemma resample {U : Type} [Fintype U] [DecidableEq U] (p : U) (g : (U → B) → ℝ) :
    mean g = mean fun u => mean fun b => g (Function.update u p b) := by
  let swap (v : (U → B) × B) := (Function.update v.1 p v.2,v.1 p)
  have invol : Function.Involutive swap := by
    rintro ⟨u,b⟩; simp [swap,Function.update_idem,Function.update_eq_self]
  have t : mean (fun v : (U → B) × B => g v.1) =
      mean (fun v : (U → B) × B => g (Function.update v.1 p v.2)) := by
    unfold mean
    congr 1
    apply Fintype.sum_equiv (Function.Involutive.toPerm swap invol)
    rintro ⟨a,b⟩
    exact congrArg (fun v => g v.1) (invol (a,b)).symm
  rw [mean_prod,mean_prod] at t
  simpa only [mean_const] using t

lemma UniformRows.law [Fintype X] {r : ℕ} {a : S → Addr X K B}
    (h : UniformRows r a) : AddressLaw r a := by
  intro J hj p _ g loc
  rw [h J hj g loc, resample p g]
  symm
  apply h J hj (fun u => mean fun b => g (Function.update u p b))
  intro u v e
  congr 1
  funext b
  apply loc
  intro q hq
  by_cases bq : q = p
  · subst q; rw [Function.update_same, Function.update_same]
  · rw [Function.update_noteq bq,Function.update_noteq bq]; exact e _ hq

/-- An ordinary seed-dependent constant, input, or output of an earlier
    gate in a circuit with fixed wiring. No extra memory or proof inputs. -/
inductive Raw (input : X → N → Bool) (D : ℕ → S → X → Bool) (i : ℕ) :
    (S → X → Bool) → Prop where
  | bit (f : S → Bool) : Raw input D i (fun s _ => f s)
  | var (j : N) : Raw input D i (fun _ x => input x j)
  | back (j : ℕ) (h : j < i) : Raw input D i (D j)

/-- Standard r-wise generator with decoded addresses. Only hypotheses
    about an ordinary Boolean circuit and its output law. -/
structure Generator (input : X → N → Bool) (a : S → Addr X K B)
    (z : S → X → Noise K) where
  cost : ℕ
  D : ℕ → S → X → Bool
  step : ∀ i < cost, ∃ o : Op, ∃ u v, Raw input D i u ∧ Raw input D i v ∧
    ∀ s x, D i s x = o.eval (u s x) (v s x)
  decoded : ∀ j b, Raw input D cost (fun s x => decide (a s (x,j) = b))
  flag : ∀ e, Raw input D cost (fun s x => decide ((z s x).1 = e))
  bits : ∀ j, Raw input D cost (fun s x => (z s x).2 j)

lemma Raw.lift {D : ℕ → S → X → Bool} {i : ℕ} {u : S → X → Bool}
    (h : Raw E.input D i u) : Ready E (fun j => fixed (D j)) i (fixed u) := by
  cases h with
  | bit f => exact .fixedBit f
  | var j => exact .input j
  | back j e => exact .prior j e

lemma compile (G : Generator E.input E.hash E.noise) :
    ∃ A : Tape E, A.len = G.cost ∧ Loaded A := by
  let Y : ℕ → Wire X K B S := fun i => fixed (G.D i)
  have valid : ∀ i < G.cost, Step E Y i (Y i) := by
    intro i hi
    obtain ⟨o,u,v,hu,hv,eq⟩ := G.step i hi
    refine ⟨Safe.fixedWire _,o,fixed u,fixed v,hu.lift,hv.lift,?_⟩
    intro s x; left; funext _y
    simp [Y,fixed,eq]
  exact ⟨⟨G.cost,Y,valid⟩,rfl,fun j b => (G.decoded j b).lift,fun e => (G.flag e).lift,
    fun j => (G.bits j).lift⟩
end Pub49
