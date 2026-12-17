import Pub49Cube
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval
open Finset
noncomputable section
namespace Pub49.Check
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]

def residual (c : T → ℚ) (f : T → I → Bool → ℚ) (x : I → Bool) : ℚ :=
  ∑ t, c t * ∏ i, f t i (x i)
def gram (c : T → ℚ) (f : T → I → Bool → ℚ) : ℚ :=
  ∑ t, ∑ u, c t * c u *
    ∏ i, (f t i false * f u i false + f t i true * f u i true)

lemma energy (c : T → ℚ) (f : T → I → Bool → ℚ) :
    ∑ x, residual c f x ^ 2 = gram c f := by
  unfold residual gram
  simp_rw [sq,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  have e (x : I → Bool) : c t * (∏ i, f t i (x i)) * (c u * ∏ i, f u i (x i)) =
      c t * c u * ∏ i, (f t i (x i) * f u i (x i)) := by rw [prod_mul_distrib]; ring
  simp_rw [e]
  rw [← mul_sum,← Fintype.prod_sum (fun i b => f t i b * f u i b)]
  simp only [Fintype.sum_bool,add_comm]

theorem gram_zero_iff (c : T → ℚ) (f : T → I → Bool → ℚ) :
    gram c f = 0 ↔ ∀ x, residual c f x = 0 := by
  rw [← energy]
  constructor
  · intro h x
    have a := single_le_sum (f := fun x => residual c f x ^ 2)
      (fun i _ => sq_nonneg _) (mem_univ x)
    rw [h] at a
    exact sq_eq_zero_iff.mp (a.antisymm (sq_nonneg _))
  · intro h; simp [h]

open Polynomial
def node (j : ℕ) := (2:ℚ)^j
lemma node_inj : Function.Injective node := by
  exact (pow_right_strictMono (by norm_num : (1:ℚ) < 2)).injective

/-- Lagrange formula for the nodes in Theorem 5. At zero the requested
    value is zero by the field convention for division by zero. -/
def lag (B : ℕ) : ℚ[X] :=
  ∑ t ∈ range (B+1), C ((-1:ℚ) / (t : ℚ)) *
    ∏ i ∈ (range (B+1)).erase t, ((X - C (node i)) * C ((node t - node i)⁻¹))

lemma interpolate {t B : ℕ} (h : t ≤ B) : (lag B).eval (node t) = -1 / (t:ℚ) := by
  have ht : t ∈ range (B+1) := mem_range.mpr (by omega)
  unfold lag
  rw [eval_finset_sum,sum_eq_single t]
  · rw [eval_mul,eval_C,eval_prod,prod_eq_one,mul_one]
    intro i hi
    have e := (mem_erase.mp hi).1
    have n : node t - node i ≠ 0 := sub_ne_zero.mpr (fun a => e (node_inj a.symm))
    rw [eval_mul,eval_sub,eval_X,eval_C,eval_C,mul_inv_cancel₀ n]
  · intro u _ ne
    rw [eval_mul,eval_prod,prod_eq_zero (mem_erase.mpr ⟨ne.symm,ht⟩),mul_zero]
    simp
  · exact fun n => False.elim (n ht)

lemma lag_degree (B : ℕ) : (lag B).natDegree ≤ B := by
  apply natDegree_sum_le_of_forall_le
  intro t ht
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  apply (natDegree_prod_le _ _).trans
  apply (sum_le_sum (g := fun _ => 1) ?_).trans
  · simp [card_erase_of_mem ht]
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C,add_zero]
  exact natDegree_X_sub_C_le _

lemma coefficients (B : ℕ) (x : ℚ) :
    ∑ j ∈ range (B+1), (lag B).coeff j * x^j = (lag B).eval x := by
  have eq := congrArg (fun p : ℚ[X] => p.eval x)
    ((lag B).as_sum_range' (B+1) (Nat.lt_succ_of_le (lag_degree B)))
  simpa only [eval_finset_sum,eval_monomial] using eq.symm
end Pub49.Check
