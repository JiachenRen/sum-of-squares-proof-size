import Pub49Guard
open Finset
noncomputable section
namespace Pub49
set_option linter.unusedSectionVars false
variable {N X K B S : Type} [Fintype K] [DecidableEq K] [Nonempty B] [Fintype B] [DecidableEq B]
  [Fintype S] [Nonempty S] [DecidableEq X]
variable {E : Env N X K B S}

variable {g : ℕ}

inductive Kind where | fixed | input | back
deriving DecidableEq

/-- All the structural variables and every port and output on each row.
    Gates are numbered from zero. Unused back indices can be omitted. -/
inductive Var (N X : Type) (g : ℕ) where
  | op (i : Fin g) (o : Op)
  | src (i : Fin g) (b : Bool) (k : Kind)
  | literal (i : Fin g) (b : Bool)
  | ix (i : Fin g) (b : Bool) (j : N)
  | prev (i : Fin g) (b : Bool) (j : Fin g)
  | port (i : Fin g) (b : Bool) (x : X)
  | output (i : Fin g) (x : X)
deriving DecidableEq

structure Route (N : Type) (g : ℕ) (i : Fin g) where
  kind : Kind
  ix : N
  prev : Fin g
  earlier : i.val ≠ 0 → prev < i
  allowed : kind = .back → prev < i

structure Layout (N : Type) (g : ℕ) where
  op : Fin g → Op
  src : ∀ i : Fin g, Bool → Route N g i

variable [DecidableEq N]
def fill (L : Layout N g) (input : X → N → Bool)
    (c : Fin g → Bool → Bool) (out : Fin g → X → Bool) : Cube (Var N X g)
  | .op i o => decide (L.op i = o)
  | .src i b k => decide ((L.src i b).kind = k)
  | .literal i b => c i b
  | .ix i b j => decide ((L.src i b).ix = j)
  | .prev i b j => decide ((L.src i b).prev = j ∧ j < i)
  | .port i b x =>
      match (L.src i b).kind with
      | .fixed => c i b
      | .input => input x (L.src i b).ix
      | .back => out (L.src i b).prev x
  | .output i x => out i x

/-- Any polynomial vanishing on every legal routing is allowed for free.
    In particular this includes all source selectors, exclusions and links,
    with no requirement of honest operation outputs in this constructor. -/
inductive Equation (input : X → N → Bool) (f : X → Bool) (g : ℕ) :
    Fn (Var N X g) → Prop where
  | wiring (p : Fn (Var N X g))
      (vanish : ∀ L c out, p (fill L input c out) = 0) : Equation input f g p
  | operation (i : Fin g) (o : Op) (x : X) :
      Equation input f g (fun z => bit (z (.op i o)) * (bit (z (.output i x)) -
        o.poly (bit (z (.port i false x))) (bit (z (.port i true x)))))
  | result (i : Fin g) (last : i.val + 1 = g) (x : X) :
      Equation input f g (fun z => bit (z (.output i x)) - bit (f x))

lemma first_gate (L : Layout N g) (i : Fin g) (hi : i.val = 0) (b : Bool) :
    (L.src i b).kind ≠ .back := by
  intro e
  have u := (L.src i b).allowed e
  omega

/-- A real wire and its fixed address description. In particular the routing
    does not get to see either the random seed or a future input row. -/
structure Port (A : Tape E) (i : Fin A.len) where
  route : Route N A.len i
  value : Signal S (K × B)
  cheap : Exposed (fun s => addr (E.hash s)) E.noise value

def Port.signal {A : Tape E} {i : Fin A.len} (t : Port A i) : Wire X K B S :=
  match t.route.kind with
  | .fixed => fun s _ y => t.value s y
  | .input => fixed (fun _ x => E.input x t.route.ix)
  | .back => A.out t.route.prev.val

variable [Nonempty N]
def fallback (i : Fin g) (k : Kind) (h : k ≠ .back) (j : N) : Route N g i :=
  ⟨k,j,⟨0,Nat.zero_lt_of_lt i.isLt⟩,fun a => Nat.pos_of_ne_zero a,fun a => (h a).elim⟩
lemma portOf (A : Tape E) (i : Fin A.len) {w : Wire X K B S}
    (h : Ready E A.out i.val w) : ∃ t : Port A i, t.signal = w := by
  let d : N := Classical.choice (inferInstance : Nonempty N)
  cases h with
  | fixedBit c =>
    exact ⟨⟨fallback i .fixed (by decide) d,fun s _ => c s,
      .point (fun _ => Or.inl (fun _ _ => rfl))⟩,rfl⟩
  | slot p =>
    exact ⟨⟨fallback i .fixed (by decide) d,fun _ y => y p,
      .point (fun _ => Or.inr ⟨p,fun _ => rfl⟩)⟩,rfl⟩
  | input j =>
    exact ⟨⟨fallback i .input (by decide) j,fun _ _ => false,
      .point (fun _ => Or.inl (fun _ _ => rfl))⟩,rfl⟩
  | prior j hj =>
    exact ⟨⟨⟨.back,d,⟨j,by omega⟩,fun _ => hj,fun _ => hj⟩,fun _ _ => false,
      .point (fun _ => Or.inl (fun _ _ => rfl))⟩,rfl⟩

structure Node (A : Tape E) (i : Fin A.len) where
  op : Op
  port : Bool → Port A i
  safe : ∀ b, Safe E (port b).signal
  discrepancy : ∀ s x, ErrorForm (addr (E.hash s)) E.target
    (fun y => bit (A.out i.val s x y) - bit (op.eval
      ((port false).signal s x y) ((port true).signal s x y)))

lemma node_exists (A : Tape E) (i : Fin A.len) : Nonempty (Node A i) := by
  obtain ⟨o,u,v,hu,hv,ok⟩ := (A.valid _ i.isLt).source
  obtain ⟨a,ha⟩ := portOf A i hu
  obtain ⟨b,hb⟩ := portOf A i hv
  refine ⟨⟨o,fun t => if t then b else a,?_,?_⟩⟩
  · intro t
    cases t
    · simpa only [Bool.false_eq_true,if_false,ha] using
        (show Safe E a.signal from ha.symm ▸ A.safe (hu.extend i.isLt.le (fun _ _ => rfl)))
    · simp only [if_true,hb]
      exact A.safe (hv.extend i.isLt.le (fun _ _ => rfl))
  · simpa only [Bool.false_eq_true,if_false,if_true,ha,hb] using ok

abbrev Net (A : Tape E) := ∀ i : Fin A.len, Node A i
variable {A : Tape E}
def layout (t : Net A) : Layout N A.len :=
  ⟨fun i => (t i).op,fun i b => ((t i).port b).route⟩
def install (t : Net A) (s : S) (y : Cube (K × B)) : Cube (Var N X A.len) :=
  fill (layout t) E.input (fun i b => ((t i).port b).value s y) (fun i x => A.out i.val s x y)
lemma installed_port (t : Net A) (s : S) (y : Cube (K × B)) (i : Fin A.len) (b : Bool) (x : X) :
    install t s y (.port i b x) = ((t i).port b).signal s x y := by
  simp only [install,fill,layout,Port.signal]
  cases ((t i).port b).route.kind <;> rfl

lemma every_wire (t : Net A) (w : Var N X A.len) :
    Exposed (fun s => addr (E.hash s)) E.noise (fun s y => install t s y w) := by
  cases w with
  | op _ _ | src _ _ _ | ix _ _ _ | prev _ _ _ => exact .point (fun _ => Or.inl (fun _ _ => rfl))
  | literal i b => exact ((t i).port b).cheap
  | port i b x => simp_rw [installed_port]; exact (t i).safe b x
  | output i x => exact (A.valid i.val i.isLt).safe x

lemma every_equation (t : Net A) (last : ∀ i : Fin A.len, i.val+1 = A.len → A.out i.val = answer E)
    {p : Fn (Var N X A.len)} (hp : Equation E.input E.target A.len p) (s : S) :
    ErrorForm (addr (E.hash s)) E.target (pull (install t s) p) := by
  cases hp with
  | wiring p vanish => left; funext y; exact vanish _ _ _
  | operation i o x =>
    by_cases h : (t i).op = o
    · subst o
      have eq (y) : bit (install t s y (.op i (t i).op)) = 1 := by
        simp [install,fill,layout,bit]
      have re : ∀ (p : Fn (Var N X A.len)), pull (install t s) p = (fun y => p (install t s y)) :=
        fun _ => rfl
      simp only [re,eq,one_mul,installed_port,Op.realize]
      exact (t i).discrepancy s x
    · left
      funext y
      simp [pull,install,fill,layout,h,bit]
  | result i e x =>
    left; funext y
    simp [pull,install,fill,last i e,answer,fixed]
end Pub49
