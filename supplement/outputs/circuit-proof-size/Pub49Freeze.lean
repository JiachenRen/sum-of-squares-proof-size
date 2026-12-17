import Pub49Exposure
open Finset
open scoped symmDiff
noncomputable section
namespace Pub49
set_option linter.unusedSectionVars false
variable {I X : Type} [DecidableEq I] [DecidableEq X]

variable [Fintype I] {S : Type} [Fintype S] [Nonempty S]

lemma rows_live (R : X → Finset I) (f : Freeze I) (J : Finset X) :
    rows (fun x => live f (R x)) J = live f (rows R J) := by
  ext i
  by_cases h : 1 < (f i).val
  · simp [live,rows,h]
  · norm_num [live,rows,h,pm]

/-- The probability of freezing a slot to each value is exactly 1/128. -/
lemma freeze_one : mean (fun a : Fin 128 => if 1 < a.val then (1/9 : ℝ) else 1) = 1/8 := by
  have e (a : Fin 128) :
      (if 1 < a.val then (1/9 : ℝ) else 1) =
        (1/9) + (8/9) * (mark (a = 0) + mark (a = 1)) := by
    by_cases h : 1 < a.val
    · have a0 : a ≠ 0 := by omega
      have a1 : a ≠ 1 := by omega
      simp [h,a0,a1]
    · have ha : a = 0 ∨ a = 1 := by omega
      rcases ha with rfl|rfl <;> norm_num [mark]
  simp_rw [e]
  rw [mean_add, mean_const, mean_mul, mean_add]
  change (1:ℝ)/9 + 8/9 * (prob (fun a : Fin 128 => a = 0) + prob (fun a : Fin 128 => a = 1)) = _
  rw [prob_eq,prob_eq,Fintype.card_fin]
  norm_num

lemma thin_moment (A : Finset I) :
    mean (fun f : Freeze I => (1/9 : ℝ)^(live f A).card) = (1/8 : ℝ)^A.card := by
  let g (i : I) (a : Fin 128) :=
    if i ∈ A then (if 1 < a.val then (1/9 : ℝ) else 1) else 1
  have e (f : Freeze I) : (1/9 : ℝ)^(live f A).card = ∏ i, g i (f i) := by
    have e' : ∏ i ∈ A, g i (f i) = ∏ i, g i (f i) := by
      apply prod_subset (subset_univ _)
      intro i _ hi; simp [g,hi]
    rw [← e', ← prod_const, live, prod_filter]
    apply prod_congr rfl
    intro i hi; simp [g,hi]
  simp_rw [e]
  rw [mean_pi]
  have e' : ∏ i ∈ A, mean (g i) = ∏ i, mean (g i) := by
    apply prod_subset (subset_univ _)
    intro i _ hi; simp [g,hi,mean_const]
  rw [← e', ← prod_const]
  apply prod_congr rfl
  intro i hi
  simpa only [g,if_pos hi] using (show mean (g i) = 1/8 from by
    simp only [g,if_pos hi]; exact freeze_one)

def potential (A : Finset I) : ℝ := (1/8 : ℝ)^A.card
lemma shortage (N : ℕ) (A : S → Finset I)
    (bound : mean (fun s => potential (A s)) ≤ (1/4 : ℝ)^N) :
    prob (fun w : S × Freeze I => 2 * (live w.2 (A w.1)).card < N) ≤ (3/4)^N := by
  have g (k : ℕ) : mark (2*k < N) ≤ (3:ℝ)^N * (1/9)^k := by
    by_cases h : 2*k < N
    · rw [mark_on h,one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
      calc (9:ℝ)^k = 3^(2*k) := by norm_num [pow_mul]
           _ ≤ 3^N := pow_le_pow_right (by norm_num) h.le
    · rw [mark_off h]; positivity
  rw [prob_prod]
  apply (mean_mono (g := fun s => 3^N * potential (A s)) ?_).trans
  · rw [mean_mul, show (3/4:ℝ)^N = (3:ℝ)^N * (1/4)^N by rw [← mul_pow]; norm_num]
    exact mul_le_mul_of_nonneg_left bound (by positivity)
  intro s
  dsimp only
  unfold prob potential
  rw [← thin_moment,← mean_mul]
  exact mean_mono fun f => g _

lemma potential_step (A : Finset I) (i : I) :
    potential (A ∆ {i}) ≤ potential A * (1/8 + 8 * mark (i ∈ A)) := by
  by_cases h : i ∈ A
  · have e : A ∆ ({i} : Finset I) = A.erase i := by
      ext j
      by_cases hj : j = i <;> simp [symmDiff_def,h,hj]
    have a := card_erase_add_one h
    rw [e, mark_on h]
    unfold potential
    rw [← a,pow_succ]
    nlinarith [show (0:ℝ) ≤ (1/8 : ℝ)^(A.erase i).card by positivity]
  · have e : A ∆ ({i} : Finset I) = insert i A := by
      ext j
      by_cases hj : j = i <;> simp [symmDiff_def,h,hj]
    rw [e,mark_off h]
    simp [potential,card_insert_of_not_mem h,pow_succ]

/-- For any one section, with at most r occupied slots, averaging a new
    uniform address shrinks the potential by a factor of at least four. -/
lemma scatter_step {B : Type} [Fintype B] [Nonempty B] [DecidableEq B]
    (t : B → I) (A : Finset I)
    (room : 64 * (univ.filter fun b => t b ∈ A).card ≤ Fintype.card B) :
    mean (fun b => potential (A ∆ {t b})) ≤ potential A * (1/4) := by
  have c : mean (fun b => mark (t b ∈ A)) ≤ 1/64 := by
    have p (b : B) : mark (t b ∈ A) = if t b ∈ A then (1:ℝ) else 0 := by
      by_cases e : t b ∈ A <;> simp [e]
    unfold mean
    simp_rw [p]
    rw [← sum_filter, sum_const, nsmul_eq_mul,mul_one]
    have pos : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ pos]
    have h : (64 : ℝ) * (univ.filter fun b => t b ∈ A).card ≤ Fintype.card B := by exact_mod_cast room
    linarith
  refine (mean_mono (fun b => potential_step A (t b))).trans ?_
  rw [mean_mul, mean_add, mean_const, mean_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (by unfold potential; positivity)
end Pub49
