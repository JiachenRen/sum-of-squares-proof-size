import Pub49Identity
open Finset
noncomputable section
namespace Pub49.Check
variable {V : Type}

/-- Constants, input bits and complemented bits. -/
inductive Lit (V : Type)
  | const (b : Bool)
  | var (v : V) (flip : Bool)
def Lit.atBit (x : Cube V) : Lit V → Bool
  | .const b => b
  | .var v flip => xor (x v) flip
def Lit.neg : Lit V → Lit V
  | .const b => .const (!b)
  | .var v flip => .var v (!flip)
@[simp] lemma Lit.comp (x : Cube V) (a : Lit V) : Lit.atBit x a.neg = !(Lit.atBit x a) := by
  cases a with
  | const b => rfl
  | var v b => cases h : x v <;> cases b <;> simp [Lit.neg,Lit.atBit,h]

def qbit (b : Bool) : ℚ := if b then 1 else 0
structure Affine (V : Type) where
  a : Lit V
  b : Lit V
  offset : ℚ
  u : ℚ
  v : ℚ
def Affine.eval (x : Cube V) (p : Affine V) : ℚ :=
  p.offset + p.u * qbit (Lit.atBit x p.a) + p.v * qbit (Lit.atBit x p.b)
def run (x : Cube V) (l : List (Affine V)) : ℚ := (l.map (Affine.eval x)).prod
lemma run_append (x : Cube V) (l m : List (Affine V)) :
    run x (l ++ m) = run x l * run x m := by simp [run]

/-- Reciprocals of the two unary denominators are given explicitly as affine
    tables. There are four factors, with the leading c absorbed in the first. -/
def four (a b : Lit V) (c : ℚ) : List (Affine V) :=
  let q := c⁻¹
  [⟨a.neg,b.neg,c,c*(q-1),c⟩,
   ⟨a.neg,b.neg,1,0,-1/2⟩,
   ⟨a.neg,b.neg,1,q,q-1⟩,
   ⟨a.neg,b.neg,1,(1+q)⁻¹-1,0⟩]
lemma four_eval (x : Cube V) (a b : Lit V) {c : ℚ} (hc : 0 < c) :
    run x (four a b c) = if Lit.atBit x a && Lit.atBit x b then c else 1 := by
  simp only [run,four,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Affine.eval,Lit.comp]
  cases Lit.atBit x a <;> cases Lit.atBit x b <;> norm_num [qbit] <;>
    field_simp <;> ring

def penalty (a b c : Bool) : ℕ :=
  if c then (if a && b then 0 else if a || b then 1 else 3) else if a && b then 1 else 0
lemma penalty_quad (a b c : Bool) :
    (penalty a b c : ℚ) =
      qbit a*qbit b - 2*qbit a*qbit c - 2*qbit b*qbit c + 3*qbit c := by
  cases a <;> cases b <;> cases c <;> norm_num [penalty,qbit]
lemma penalty_bound (a b c : Bool) : penalty a b c ≤ 3 := by
  cases a <;> cases b <;> cases c <;> decide
lemma penalty_zero (a b c : Bool) : penalty a b c = 0 ↔ c = (a && b) := by
  cases a <;> cases b <;> cases c <;> decide

structure Rule (V : Type) where
  a : Lit V
  b : Lit V
  c : Lit V
def Rule.weight (x : Cube V) (p : Rule V) : ℕ :=
  penalty (Lit.atBit x p.a) (Lit.atBit x p.b) (Lit.atBit x p.c)
def Rule.valid (x : Cube V) (p : Rule V) : Prop :=
  Lit.atBit x p.c = (Lit.atBit x p.a && Lit.atBit x p.b)
def Rule.factors (j : ℕ) (p : Rule V) : List (Affine V) :=
  let q := node j
  four p.a p.b q ++ four p.a p.c (q^2)⁻¹ ++ four p.b p.c (q^2)⁻¹ ++
    [⟨p.c,p.c,1,q^3-1,0⟩]

lemma rule_eval (x : Cube V) (p : Rule V) (j : ℕ) :
    run x (Rule.factors j p) = node j ^ Rule.weight x p := by
  have hp : 0 < node j := by unfold node; positivity
  have h : 0 < (node j ^ 2)⁻¹ := by positivity
  unfold Rule.factors
  dsimp only
  rw [run_append,run_append,run_append,four_eval _ _ _ hp,four_eval _ _ _ h,four_eval _ _ _ h]
  simp only [run,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Affine.eval,Rule.weight]
  cases Lit.atBit x p.a <;> cases Lit.atBit x p.b <;> cases Lit.atBit x p.c <;>
    norm_num [penalty,qbit] <;> field_simp <;> ring

def costQ (x : Cube V) (ps : List (Rule V)) := (ps.map (Rule.weight x)).sum
lemma cost_cons (x : Cube V) (p : Rule V) (ps : List (Rule V)) :
    costQ x (p :: ps) = Rule.weight x p + costQ x ps := by simp [costQ]
def factors (ps : List (Rule V)) (j : ℕ) := ps.bind (Rule.factors j)
lemma total_bound (x : Cube V) (ps : List (Rule V)) : costQ x ps ≤ 3*ps.length := by
  induction ps with
  | nil => simp [costQ]
  | cons p ps ih =>
    have h : Rule.weight x p ≤ 3 := penalty_bound _ _ _
    rw [cost_cons]
    rw [List.length_cons]; omega
lemma total_zero (x : Cube V) (ps : List (Rule V)) :
    costQ x ps = 0 ↔ ∀ p ∈ ps, Rule.valid x p := by
  induction ps with
  | nil => simp [costQ]
  | cons p ps ih =>
    rw [cost_cons]
    simp [ih,Rule.weight,Rule.valid,penalty_zero]

lemma factor_count (ps : List (Rule V)) (j : ℕ) :
    (factors ps j).length = 13 * ps.length := by
  induction ps with
  | nil => simp [factors]
  | cons p ps ih =>
    change (Rule.factors j p ++ factors ps j).length = _
    rw [List.length_append,ih,List.length_cons]
    have s : (Rule.factors j p).length = 13 := rfl
    omega

lemma factors_eval (x : Cube V) (ps : List (Rule V)) (j : ℕ) :
    run x (factors ps j) = node (costQ x ps)^j := by
  have eq (k : ℕ) : node k ^ j = node j ^ k := by
    unfold node; rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [eq]
  induction ps with
  | nil => simp [factors,run,costQ]
  | cons p ps ih =>
    rw [cost_cons]
    change run x (Rule.factors j p ++ factors ps j) = node j ^ (Rule.weight x p + costQ x ps)
    rw [run_append,rule_eval,ih,pow_add]
end Pub49.Check
