import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Order.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Finset
open scoped symmDiff
noncomputable section
namespace Pub49
set_option linter.unusedSectionVars false
variable {I X : Type} [DecidableEq I] [DecidableEq X]

/- Boolean functions on the *whole* cube. No formal equality test is needed. -/
abbrev Cube (I : Type) := I → Bool
abbrev Fn (I : Type) := Cube I → ℝ

def bit (b : Bool) : ℝ := if b then 1 else 0
def pm (b : Bool) : ℝ := if b then -1 else 1
lemma pm_mul (b : Bool) : pm b * pm b = 1 := by cases b <;> simp [pm]
lemma pm_xor (b c : Bool) : pm (xor b c) = pm b * pm c := by
  cases b <;> cases c <;> simp [pm]
lemma pm_bit (b : Bool) : pm b = 1 - 2 * bit b := by cases b <;> norm_num [pm, bit]

lemma squareProd {s : Finset I} {a : I → ℝ} (h : ∀ i, a i * a i = 1) :
    (∏ i ∈ s, a i) * ∏ i ∈ s, a i = 1 := by
  rw [← prod_mul_distrib]
  simp [h]

lemma xorProd {a : I → ℝ} (h : ∀ i, a i * a i = 1) (A B : Finset I) :
    ∏ i ∈ A ∆ B, a i = (∏ i ∈ A, a i) * ∏ i ∈ B, a i := by
  rw [← prod_union_inter, symmDiff_eq_sup_sdiff_inf]
  have e := prod_sdiff (f := a) (show A ∩ B ⊆ A ∪ B from
    Subset.trans inter_subset_left subset_union_left)
  change ∏ i ∈ (A ∪ B) \ (A ∩ B), a i = _
  rw [← e, mul_assoc, squareProd h, mul_one]

lemma xorCard (A B : Finset I) : (A ∆ B).card ≤ A.card + B.card :=
  (card_le_card (show A ∆ B ⊆ A ∪ B from symmDiff_le_sup)).trans (card_union_le _ _)

lemma xorCancel (A B C : Finset I) : (A ∆ B) ∆ (B ∆ C) = A ∆ C := by
  rw [symmDiff_assoc, ← symmDiff_assoc B, symmDiff_self, bot_symmDiff]

def ch (A : Finset I) : Fn I := fun y => ∏ i ∈ A, pm (y i)
@[simp] lemma ch_empty : ch (∅ : Finset I) = 1 := by ext; simp [ch]
lemma ch_xor (A B : Finset I) : ch (A ∆ B) = ch A * ch B := by
  funext y
  exact xorProd (a := fun i => pm (y i)) (fun _ => pm_mul _) A B

/-- A polynomial represented by a sum of characters of bounded weight. -/
inductive Low (D : ℕ) : Fn I → Prop
  | basis (A : Finset I) (h : A.card ≤ D) : Low D (ch A)
  | add {f g} : Low D f → Low D g → Low D (f + g)
  | scale (c : ℝ) {f} : Low D f → Low D (fun y => c * f y)

variable {D E : ℕ} {f g : Fn I}
lemma Low.const (c : ℝ) : Low (I := I) D (fun _ => c) := by
  simpa using (Low.scale c (Low.basis (∅ : Finset I) (D := D) (by simp)))

lemma Low.mono (h : Low D f) (he : D ≤ E) : Low E f := by
  induction h with
  | basis A ha => exact .basis A (ha.trans he)
  | add _ _ i j => exact .add i j
  | scale c _ i => exact .scale c i

lemma Low.mul (hf : Low D f) (hg : Low E g) : Low (D+E) (f*g) := by
  induction hf with
  | basis A ha =>
    induction hg with
    | basis B hb =>
      rw [← ch_xor]
      exact .basis _ ((xorCard A B).trans (Nat.add_le_add ha hb))
    | add _ _ i j => rw [mul_add]; exact .add i j
    | scale c _ i =>
      convert i.scale c using 1
      ext; simp only [Pi.mul_apply]; ring
  | add _ _ i j => rw [add_mul]; exact .add i j
  | scale c _ i =>
    convert i.scale c using 1
    ext; simp only [Pi.mul_apply]; ring

lemma Low.sum {T : Type} {u : T → Fn I} (s : Finset T) (h : ∀ i ∈ s, Low D (u i)) :
    Low D (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Low.const 0
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact .add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

def Uses (s : Finset I) (f : Fn I) : Prop :=
  ∀ y z, (∀ i ∈ s, y i = z i) → f y = f z

lemma Uses.low {s : Finset I} (h : Uses s f) : Low s.card f := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have e : f = fun _ => f (fun _ => false) := funext fun y => h _ _ (by simp)
    rw [e]; exact Low.const _
  | @insert i s hi ih =>
    let u (b : Bool) : Fn I := fun y => f (Function.update y i b)
    have hu (b : Bool) : Low s.card (u b) := by
      apply ih
      intro y z eq
      change f (Function.update y i b) = f (Function.update z i b)
      refine h (Function.update y i b) (Function.update z i b) ?_
      intro j hj
      by_cases e : j = i
      · subst j
        rw [Function.update_same, Function.update_same]
      · rw [Function.update_noteq e, Function.update_noteq e]
        exact eq j ((mem_insert.mp hj).resolve_left e)
    have v (b : Bool) : Low 1 (fun y : Cube I => if y i = b then (1 : ℝ) else 0) := by
      convert ((Low.const (D := 1) 1).add
        ((Low.basis ({i} : Finset I) (by simp : ({i} : Finset I).card ≤ 1)).scale (pm b))).scale (1/2) using 1
      funext y
      cases b <;> cases e : y i <;> norm_num [Pi.add_apply, ch, pm, e]
    rw [card_insert_of_not_mem hi]
    convert ((hu true).mul (v true)).add ((hu false).mul (v false)) using 1
    funext y
    cases e : y i <;> simp [u, ← e, Function.update_eq_self]

variable [Fintype I]
def avg (f : Fn I) : ℝ := (∑ y, f y) / Fintype.card (Cube I)

lemma avg_ch (A : Finset I) : avg (ch A) = if A = ∅ then 1 else 0 := by
  by_cases ha : A = ∅
  · have hp : (Fintype.card (Cube I) : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero (α := Cube I))
    simp [ha, avg, hp, div_self]
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr ha
  let flip (y : Cube I) : Cube I := Function.update y i (! y i)
  have inv : Function.Involutive flip := by
    intro y
    simp [flip, Function.update_idem, Function.update_eq_self]
  have neg (y : Cube I) : ch A (flip y) = -ch A y := by
    unfold ch
    rw [← prod_erase_mul _ _ hi, ← prod_erase_mul A (fun j => pm (y j)) hi]
    have a : ∏ j ∈ A.erase i, pm (flip y j) = ∏ j ∈ A.erase i, pm (y j) := by
      apply prod_congr rfl
      intro j hj
      simp [flip, Function.update_noteq (mem_erase.mp hj).1]
    rw [a]
    simp only [flip, Function.update_same]
    cases y i <;> simp [pm]
  have e := Fintype.sum_equiv (Function.Involutive.toPerm flip inv)
    (fun y => -ch A y) (ch A) (fun y => (neg y).symm)
  rw [sum_neg_distrib] at e
  have hz : ∑ y, ch A y = 0 := by linarith
  simp [avg, hz, ha]

/-- Signed Fourier evaluation, defined even for functions of unbounded degree. -/
def phi (w : Finset I → ℝ) (f : Fn I) : ℝ := ∑ A, w A * avg (ch A * f)

lemma phi_ch (w : Finset I → ℝ) (A : Finset I) : phi w (ch A) = w A := by
  unfold phi
  simp_rw [← ch_xor, avg_ch, show (∅ : Finset I) = ⊥ from rfl, symmDiff_eq_bot]
  simp

lemma phi_add (w : Finset I → ℝ) (f g : Fn I) : phi w (f + g) = phi w f + phi w g := by
  simp only [phi, avg, mul_add, Pi.add_apply, sum_add_distrib, add_div]

lemma phi_scale (w : Finset I → ℝ) (c : ℝ) (f : Fn I) :
    phi w (fun y => c * f y) = c * phi w f := by
  unfold phi avg
  rw [mul_sum]
  apply sum_congr rfl
  intro A _
  simp only [Pi.mul_apply, mul_left_comm (ch A _) c, ← mul_sum]
  ring
end Pub49
