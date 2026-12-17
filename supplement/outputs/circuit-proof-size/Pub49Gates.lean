import Pub49Parity
open Finset
noncomputable section
namespace Pub49
set_option linter.unusedSectionVars false
variable {N X K B S : Type} [Fintype K] [DecidableEq K] [Fintype B] [DecidableEq B]
  [Fintype S] [Nonempty S] [DecidableEq X]

inductive Op where | conj | disj | neg
deriving DecidableEq
def Op.eval : Op → Bool → Bool → Bool
 | .conj, u, v => u && v
 | .disj, u, v => u || v
 | .neg, u, _ => !u
def Op.poly : Op → ℝ → ℝ → ℝ
 | .conj, u, v => u*v
 | .disj, u, v => u+v-u*v
 | .neg, u, _ => 1-u
lemma Op.realize (o : Op) (u v : Bool) :
    o.poly (bit u) (bit v) = bit (o.eval u v) := by
  cases o <;> cases u <;> cases v <;> norm_num [Op.poly,Op.eval,bit]

structure Env (N X K B S : Type) where
  input : X → N → Bool
  hash : S → Addr X K B
  noise : S → X → Noise K
  target : X → Bool

abbrev Wire (X K B S : Type) := S → X → Cube (K × B) → Bool
variable {E : Env N X K B S}
def fixed (u : S → X → Bool) : Wire X K B S := fun s x _ => u s x
def memory (i : K × B) : Wire X K B S := fun _ _ y => y i
def gate (o : Op) (u v : Wire X K B S) : Wire X K B S :=
  fun s x y => o.eval (u s x y) (v s x y)
def Safe (E : Env N X K B S) (u : Wire X K B S) :=
  ∀ x, Exposed (fun s => addr (E.hash s)) E.noise (fun s y => u s x y)
lemma Safe.fixedWire (u : S → X → Bool) : Safe E (fixed u) :=
  fun _ => .point (fun _ => Or.inl fun _ _ => rfl)
lemma Safe.memoryWire (i : K × B) : Safe E (memory i) :=
  fun _ => .point (fun _ => Or.inr ⟨i,fun _ => rfl⟩)

/-- Source tags do not depend on random coins. The *contents* of a
    constant port can be a seed bit or one of the memory variables. -/
inductive Ready (E : Env N X K B S) (A : ℕ → Wire X K B S) (n : ℕ) :
    Wire X K B S → Prop where
  | fixedBit (c : S → Bool) : Ready E A n (fixed (fun s _ => c s))
  | input (j : N) : Ready E A n (fixed (fun _ x => E.input x j))
  | slot (i : K × B) : Ready E A n (memory i)
  | prior (j : ℕ) (lt : j < n) : Ready E A n (A j)

structure Step (E : Env N X K B S) (A : ℕ → Wire X K B S) (n : ℕ)
    (w : Wire X K B S) : Prop where
  safe : Safe E w
  source : ∃ (o : Op) (u v : Wire X K B S), Ready E A n u ∧ Ready E A n v ∧
    ∀ s x, ErrorForm (addr (E.hash s)) E.target
      (fun y => bit (w s x y) - bit (o.eval (u s x y) (v s x y)))

lemma Ready.extend {A A' : ℕ → Wire X K B S} {n m : ℕ} {u : Wire X K B S}
    (a : Ready E A n u) (le : n ≤ m) (same : ∀ i < n, A' i = A i) : Ready E A' m u := by
  cases a with
  | fixedBit c => exact .fixedBit c
  | input j => exact .input j
  | slot i => exact .slot i
  | prior j h => rw [← same j h]; exact .prior j (h.trans_le le)
lemma Step.extend {A A' : ℕ → Wire X K B S} {n : ℕ} {w w' : Wire X K B S}
    (a : Step E A n w) (eq : w' = w) (same : ∀ i < n, A' i = A i) : Step E A' n w' := by
  subst w'
  obtain ⟨o,u,v,hu,hv,ok⟩ := a.source
  exact ⟨a.safe,o,u,v,hu.extend le_rfl same,hv.extend le_rfl same,ok⟩

structure Tape (E : Env N X K B S) where
  len : ℕ
  out : ℕ → Wire X K B S
  valid : ∀ i < len, Step E out i (out i)

namespace Tape
variable (A : Tape E)
abbrev Has := Ready E A.out A.len
lemma safe {u : Wire X K B S} (h : A.Has u) : Safe E u := by
  cases h with
  | fixedBit _ | input _ => exact Safe.fixedWire _
  | slot i => exact Safe.memoryWire _
  | prior i hi => exact (A.valid _ hi).safe

def push {w : Wire X K B S} (step : Step E A.out A.len w) : Tape E where
  len := A.len+1
  out := Function.update A.out A.len w
  valid := by
    intro i hi
    by_cases h : i = A.len
    · subst i
      exact step.extend (Function.update_same _ _ _)
        (fun j hj => Function.update_noteq hj.ne _ _)
    · exact (A.valid i (by omega)).extend (Function.update_noteq h _ _)
        (fun j hj => Function.update_noteq (by omega) _ _)

structure Grows (Z : Tape E) (cost : ℕ) : Prop where
  size : Z.len ≤ A.len + cost
  keep : ∀ {u}, A.Has u → Z.Has u

lemma refl : A.Grows A 0 := ⟨by omega,fun h => h⟩
lemma Grows.trans {A M Z : Tape E} {c d k : ℕ} (a : A.Grows M c)
    (b : M.Grows Z d) (cost : c+d ≤ k) : A.Grows Z k :=
  ⟨by have := a.size; have := b.size; omega, fun h => b.keep (a.keep h)⟩

lemma step {w : Wire X K B S} (h : Step E A.out A.len w) :
    ∃ Z : Tape E, A.Grows Z 1 ∧ Z.Has w := by
  refine ⟨A.push h,⟨le_rfl,fun t => t.extend (Nat.le_succ _) ?_⟩,?_⟩
  · exact fun i hi => Function.update_noteq hi.ne _ _
  · have e : (A.push h).out A.len = w := Function.update_same _ _ _
    exact (congrArg (A.push h).Has e).mp (.prior A.len (Nat.lt_succ_self _))

lemma compute (o : Op) {u v w : Wire X K B S} (hu : A.Has u) (hv : A.Has v)
    (safe : Safe E w) (eq : ∀ s x y, w s x y = o.eval (u s x y) (v s x y)) :
    ∃ Z : Tape E, A.Grows Z 1 ∧ Z.Has w := by
  apply A.step
  refine ⟨safe,o,u,v,hu,hv,?_⟩
  intro s x
  left; funext y
  simp [eq]
end Tape
end Pub49
