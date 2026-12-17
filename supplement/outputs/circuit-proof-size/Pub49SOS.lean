import Pub49Positive
open Finset
open scoped symmDiff
noncomputable section
namespace Pub49
set_option linter.unusedSectionVars false
variable {I X : Type} [DecidableEq I] [DecidableEq X]

variable {V P Q : Type} [DecidableEq V]
abbrev Mon (V : Type) := Finset (V × Bool)
def lit (l : V × Bool) (b : Bool) : ℝ := if b = l.2 then 1 else 0
def val (m : Mon V) : Fn V := fun z => ∏ l ∈ m, lit l (z l.1)

/-- A finite sum. Literals can have either polarity. Repeated factors are idempotent. -/
structure Poly (V : Type) where
  terms : Finset (Mon V)
  coeff : Mon V → ℝ
def Poly.eval (p : Poly V) : Fn V :=
  fun z => ∑ m ∈ p.terms, p.coeff m * val m z

variable [Fintype P] [Fintype Q]
structure Refutation (eqs : P → Fn V) (Q : Type) [Fintype Q] where
  mul : P → Poly V
  root : Q → Poly V
  identity : ∀ z, (-1 : ℝ) =
    (∑ i, (mul i).eval z * eqs i z) + ∑ j, (root j).eval z * (root j).eval z

variable {eqs : P → Fn V} (p : Refutation eqs Q)
def Refutation.size : ℕ := (∑ i, (p.mul i).terms.card) + ∑ j, (p.root j).terms.card
def Refutation.support : Finset (Mon V) :=
  (univ.biUnion fun i => (p.mul i).terms) ∪ (univ.biUnion fun j => (p.root j).terms)
lemma Refutation.distinct_le_size : p.support.card ≤ p.size :=
  (card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le)

def pull (s : Cube I → Cube V) (f : Fn V) : Fn I := fun y => f (s y)
def Reduced (s : Cube I → Cube V) (D : ℕ) (m : Mon V) :=
  ∃ S : Finset I, S.card ≤ D ∧ Uses S (pull s (val m))

lemma eval_sum {T : Type} (A : Finset T) (F : T → Fn I) (y : Cube I) :
    (∑ i ∈ A, F i) y = ∑ i ∈ A, F i y := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih => rw [sum_insert hi, sum_insert hi, Pi.add_apply, ih]

lemma Poly.low {s : Cube I → Cube V} {D : ℕ} {q : Poly V}
    (h : ∀ m ∈ q.terms, Reduced s D m) : Low D (pull s q.eval) := by
  let f (m : Mon V) : Fn I := fun y => q.coeff m * val m (s y)
  have e : pull s q.eval = ∑ m ∈ q.terms, f m := by
    funext y; simp [pull,Poly.eval,eval_sum,f]
  rw [e]
  apply Low.sum
  intro m hm
  obtain ⟨_,hc,hu⟩ := h m hm
  exact Low.scale _ (hu.low.mono hc)

theorem Refutation.obstruction [Fintype I] {r d D : ℕ} {R : X → Finset I}
    (sig : X → Bool) (h : Expansion R r d) (budget : 16 * D ≤ r*d)
    (room : d ≤ D) (hr : 2 ≤ r) (s : Cube I → Cube V)
    (wire : ∀ i, ErrorForm R sig (pull s (eqs i)))
    (red : ∀ m ∈ p.support, Reduced s D m) : False := by
  apply h.noSOS sig budget room hr
    (fun i => pull s (p.mul i).eval) (fun i => pull s (eqs i))
    (fun j => pull s (p.root j).eval) _ wire _
  · funext y
    simpa only [Pi.add_apply, eval_sum, Pi.mul_apply, pull] using p.identity (s y)
  · intro i
    apply Poly.low
    intro m hm
    exact red m (mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,hm⟩))
  · intro j
    apply Poly.low
    intro m hm
    exact red m (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hm⟩))

/-- Multiplication by a further product of up to L tableau literals. -/
lemma Reduced.extra {s : Cube I → Cube V} {D d : ℕ} {m : Mon V}
    (h : Reduced s D m) (touch : ∀ v : V, ∃ S : Finset I, S.card ≤ d ∧
      ∀ y z, (∀ i ∈ S, y i = z i) → s y v = s z v)
    (t : Mon V) : Low (D + t.card*d) (pull s (val m) * pull s (val t)) := by
  choose S size eq using touch
  obtain ⟨_,hc,hu⟩ := h
  have u : Uses (t.biUnion fun l => S l.1) (pull s (val t)) := by
    intro y z e
    apply prod_congr rfl
    intro l hl
    exact congrArg (lit l) (eq _ y z (fun i hi => e i (mem_biUnion.mpr ⟨l,hl,hi⟩)))
  have sz : (t.biUnion fun l => S l.1).card ≤ t.card*d :=
    card_biUnion_le.trans ((sum_le_sum (s := t) (g := fun _ => d) fun l _ => size l.1).trans
      (by simp))
  exact (hu.low.mono hc).mul (u.low.mono sz)
end Pub49
