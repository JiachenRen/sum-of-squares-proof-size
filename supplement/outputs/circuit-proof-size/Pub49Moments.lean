import Pub49Cube
open Finset
open scoped symmDiff
noncomputable section
namespace Pub49
set_option linter.unusedSectionVars false
variable {I X : Type} [DecidableEq I] [DecidableEq X]

variable [Fintype I] (R : X → Finset I)

def rows (J : Finset X) : Finset I :=
  univ.filter fun i => (∏ x ∈ J, pm (decide (i ∈ R x))) = -1

@[simp] lemma rows_empty : rows R ∅ = ∅ := by
  ext; norm_num [rows]
@[simp] lemma rows_singleton (x : X) : rows R {x} = R x := by
  ext i; by_cases h : i ∈ R x <;> norm_num [rows, pm, h]

lemma rows_sign (J : Finset X) (i : I) :
    (∏ x ∈ J, pm (decide (i ∈ R x))) = pm (decide (i ∈ rows R J)) := by
  let p := ∏ x ∈ J, pm (decide (i ∈ R x))
  have hp : p * p = 1 := squareProd (a := fun x => pm (decide (i ∈ R x))) (fun _ => pm_mul _)
  have h : (p - 1) * (p + 1) = 0 := by linarith
  have e : i ∈ rows R J ↔ p = -1 := by simp [rows, p]
  change p = _
  rcases mul_eq_zero.mp h with a|a
  · have b : p = 1 := by linarith
    norm_num [e,b,pm]
  · have b : p = -1 := by linarith
    norm_num [e,b,pm]

lemma rows_xor (A B : Finset X) : rows R (A ∆ B) = rows R A ∆ rows R B := by
  ext i
  rw [rows, mem_filter, xorProd (a := fun x => pm (decide (i ∈ R x))) (fun _ => pm_mul _),
    rows_sign, rows_sign]
  by_cases ha : i ∈ rows R A <;> by_cases hb : i ∈ rows R B <;>
    norm_num [symmDiff_def, pm, ha, hb]

/-- Expansion is required only for sums of at most r distinct equations. -/
structure Expansion (r d : ℕ) : Prop where
  positive : 0 < d
  small : ∀ x, (R x).card ≤ d
  large : ∀ J : Finset X, J.card ≤ r → d * J.card ≤ 2 * (rows R J).card

variable (sig : X → Bool) {r d D : ℕ}
def signs (J : Finset X) : ℝ := ∏ x ∈ J, pm (sig x)
def Short (r : ℕ) (A : Finset I) (J : Finset X) := J.card ≤ r / 2 ∧ rows R J = A
open Classical in
def weight (r : ℕ) (A : Finset I) : ℝ :=
  if h : ∃ J, Short R r A J then signs sig h.choose else 0

namespace Expansion
variable {R} (h : Expansion R r d)
include h
lemma unique {J K : Finset X} (hj : J.card ≤ r/2) (hk : K.card ≤ r/2)
    (e : rows R J = rows R K) : J = K := by
  have u := xorCard J K
  have a := h.large (J ∆ K) (by omega)
  rw [rows_xor, e, symmDiff_self, show (⊥ : Finset I) = ∅ from rfl, card_empty] at a
  have b : d * (J ∆ K).card = 0 := by omega
  have z := (Nat.mul_eq_zero.mp b).resolve_left h.positive.ne'
  exact symmDiff_eq_bot.mp (card_eq_zero.mp z)
lemma coeff {J : Finset X} (hj : J.card ≤ r/2) :
    weight R sig r (rows R J) = signs sig J := by
  have q : ∃ K, Short R r (rows R J) K := ⟨J,hj,rfl⟩
  rw [weight, dif_pos q, h.unique q.choose_spec.1 hj q.choose_spec.2]
lemma unit : weight R sig r ∅ = 1 := by
  simpa [signs] using h.coeff sig (J := ∅) (by simp)

lemma chain (budget : 16 * D ≤ r*d) {A B C : Finset I} (a : A.card ≤ D)
    (b : B.card ≤ D) (c : C.card ≤ D)
    (ab : weight R sig r (A ∆ B) ≠ 0) (bc : weight R sig r (B ∆ C) ≠ 0) :
    weight R sig r (A ∆ C) = weight R sig r (A ∆ B) * weight R sig r (B ∆ C) := by
  have short {P Q : Finset I} (p : P.card ≤ D) (q : Q.card ≤ D)
      (pq : weight R sig r (P ∆ Q) ≠ 0) :
      ∃ J, J.card ≤ r/4 ∧ rows R J = P ∆ Q := by
    unfold weight at pq
    split at pq
    next hx =>
      obtain ⟨J, hj, eq⟩ := hx
      have e := h.large J (by omega)
      rw [eq] at e
      have z := xorCard P Q
      have bound : 4 * J.card * d ≤ r * d := by nlinarith
      exact ⟨J, by have := Nat.le_of_mul_le_mul_right bound h.positive; omega, eq⟩
    next => contradiction
  obtain ⟨J,hj,ej⟩ := short a b ab
  obtain ⟨K,hk,ek⟩ := short b c bc
  have e : rows R (J ∆ K) = A ∆ C := by rw [rows_xor,ej,ek,xorCancel]
  rw [← e, ← ej, ← ek, h.coeff sig (by have := xorCard J K; omega),
    h.coeff sig (by omega), h.coeff sig (by omega)]
  exact xorProd (a := fun x => pm (sig x)) (fun _ => pm_mul _) _ _

omit h in
def classOf (R : X → Finset I) (sig : X → Bool) (r D : ℕ) (A : Finset I) :=
  univ.filter fun B : Finset I => B.card ≤ D ∧ weight R sig r (A ∆ B) ≠ 0

omit h in
def pick (S : Finset (Finset I)) : Finset I :=
  if e : S.Nonempty then e.choose else ∅

lemma pivot {A : Finset I} (a : A.card ≤ D) :
    let U := pick (classOf R sig r D A)
    U.card ≤ D ∧ weight R sig r (A ∆ U) ≠ 0 := by
  have ha : A ∈ classOf R sig r D A := by
    simp [classOf, a, show (⊥ : Finset I) = ∅ from rfl, h.unit sig]
  have e : (classOf R sig r D A).Nonempty := ⟨A,ha⟩
  dsimp only [pick]
  rw [dif_pos e]
  exact (mem_filter.mp e.choose_spec).2

lemma sameClass (budget : 16 * D ≤ r*d) {A B : Finset I} (a : A.card ≤ D)
    (b : B.card ≤ D) (ab : weight R sig r (A ∆ B) ≠ 0) :
    classOf R sig r D A = classOf R sig r D B := by
  ext C
  simp only [classOf, mem_filter, mem_univ, true_and]
  have ba : weight R sig r (B ∆ A) ≠ 0 := by rwa [symmDiff_comm]
  constructor
  · rintro ⟨c,ac⟩
    exact ⟨c, by rw [h.chain sig budget b a c ba ac]; exact mul_ne_zero ba ac⟩
  · rintro ⟨c,bc⟩
    exact ⟨c, by rw [h.chain sig budget a b c ab bc]; exact mul_ne_zero ab bc⟩

omit h in
def axis (R : X → Finset I) (sig : X → Bool) (r D : ℕ) (U : Finset I) : ℝ :=
  if U.card ≤ D ∧ pick (classOf R sig r D U) = U then 1 else 0

lemma gram (budget : 16 * D ≤ r*d) {A B : Finset I} (a : A.card ≤ D) (b : B.card ≤ D) :
    weight R sig r (A ∆ B) =
      ∑ U, axis R sig r D U * weight R sig r (U ∆ A) * weight R sig r (U ∆ B) := by
  let U := pick (classOf R sig r D A)
  have pa := h.pivot sig a
  have ua : weight R sig r (U ∆ A) ≠ 0 := by rw [symmDiff_comm]; exact pa.2
  have use : pick (classOf R sig r D U) = U := by
    rw [h.sameClass sig budget pa.1 a ua]
  rw [sum_eq_single U, axis, if_pos ⟨pa.1,use⟩, one_mul, symmDiff_comm U A]
  · by_cases ub : weight R sig r (U ∆ B) ≠ 0
    · exact h.chain sig budget a pa.1 b pa.2 ub
    · rw [not_not.mp ub, mul_zero]
      by_contra ab
      apply ub
      rw [h.chain sig budget pa.1 a b ua ab]
      exact mul_ne_zero ua ab
  · intro V _ v
    unfold axis
    split
    next hv =>
      by_cases va : weight R sig r (V ∆ A) ≠ 0
      · exact (v (hv.2.symm.trans (congrArg pick (h.sameClass sig budget hv.1 a va)))).elim
      · simp [not_not.mp va]
    next => simp
  · simp
end Expansion
end Pub49
