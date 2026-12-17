import Pub49Penalty
import Pub49Gates
open Finset
noncomputable section
namespace Pub49.Check
variable {V : Type}

/-- A common multiplier computed solely from the list of constraints.
    The expression is an explicit sum of explicit products. -/
def candidate (ps : List (Rule V)) (x : Cube V) : ℚ :=
  ∑ j ∈ range (3*ps.length+1), (lag (3*ps.length)).coeff j * run x (factors ps j)

lemma candidate_value (ps : List (Rule V)) (x : Cube V) :
    candidate ps x = -1 / (costQ x ps : ℚ) := by
  unfold candidate
  simp_rw [factors_eval]
  exact (coefficients _ _).trans (interpolate (total_bound x ps))

def certificate (ps : List (Rule V)) (x : Cube V) : ℚ :=
  (ps.map fun p => candidate ps x * (Rule.weight x p : ℚ)).sum

lemma common (ps qs : List (Rule V)) (x : Cube V) :
    (qs.map fun p => candidate ps x * (Rule.weight x p : ℚ)).sum =
      candidate ps x * (costQ x qs : ℚ) := by
  induction qs with
  | nil => simp [costQ]
  | cons p qs ih => rw [List.map_cons,List.sum_cons,ih,cost_cons,Nat.cast_add,mul_add]

lemma identity_at (ps : List (Rule V)) (x : Cube V) :
    certificate ps x = -1 ↔ ¬∀ p ∈ ps, Rule.valid x p := by
  rw [certificate,common,candidate_value,← total_zero]
  by_cases h : costQ x ps = 0
  · norm_num [h]
  · have hp : (costQ x ps : ℚ) ≠ 0 := by exact_mod_cast h
    rw [div_mul_cancel₀ _ hp]
    simp [h]

/-- Shared variable names are arbitrary. For ordinary acyclic circuit
    instances these are exactly the two input labels and the output label. -/
structure Gate (V : Type) where
  op : Op
  x : V
  y : V
  z : V
def Gate.ok (a : Cube V) (p : Gate V) :=
  a p.z = p.op.eval (a p.x) (a p.y)
def Gate.encode (p : Gate V) : Rule V := match p.op with
  | .conj => ⟨.var p.x false,.var p.y false,.var p.z false⟩
  | .disj => ⟨.var p.x true,.var p.y true,.var p.z true⟩
  | .neg => ⟨.var p.x true,.const true,.var p.z false⟩
lemma gate_check (a : Cube V) (p : Gate V) : Rule.valid a p.encode ↔ p.ok a := by
  unfold Rule.valid Gate.encode Gate.ok
  cases p.op <;> cases hx : a p.x <;> cases hy : a p.y <;> cases hz : a p.z <;>
    simp [Lit.atBit,Op.eval,hx,hy,hz]
def constraints (gs : List (Gate V)) (o : V) : List (Rule V) :=
  ⟨.var o false,.const true,.const true⟩ :: gs.map Gate.encode
def accepts (gs : List (Gate V)) (o : V) (a : Cube V) :=
  a o = true ∧ ∀ p ∈ gs, p.ok a
lemma checks (gs : List (Gate V)) (o : V) (a : Cube V) :
    (∀ p ∈ constraints gs o, Rule.valid a p) ↔ accepts gs o a := by
  have e : Rule.valid a ⟨.var o false,.const true,.const true⟩ ↔ a o = true := by
    cases hx : a o <;> simp [Rule.valid,Lit.atBit,hx]
  simp [constraints,accepts,e,gate_check]

theorem validity_iff_unsat (gs : List (Gate V)) (o : V) :
    (∀ a, certificate (constraints gs o) a = -1) ↔ ¬ ∃ a, accepts gs o a := by
  simp only [identity_at,checks,not_exists]

/-- Number of affine factor occurrences even when copying the entire
    multiplier separately for every equation. -/
theorem written_factors (gs : List (Gate V)) (o : V) :
    let ps := constraints gs o
    ps.length * (∑ j ∈ range (3*ps.length+1), (factors ps j).length) =
      (gs.length+1) * ((3*(gs.length+1)+1) * (13*(gs.length+1))) := by
  simp [factor_count,constraints]

end Pub49.Check
