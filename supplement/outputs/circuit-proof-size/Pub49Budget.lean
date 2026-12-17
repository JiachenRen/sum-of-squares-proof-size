import Pub49Chance
import Mathlib.Data.Nat.Choose.Bounds
open Finset
open scoped symmDiff
noncomputable section
namespace Pub49
set_option linter.unusedSectionVars false
variable {I X : Type} [DecidableEq I] [DecidableEq X]

lemma decay {n d : ℕ} (hd : d = 16*(n+1)) :
    (2:ℝ)^n * (3/4)^d ≤ 1/16 := by
  rw [hd,pow_mul,pow_succ,← mul_assoc,← mul_pow]
  have a : ((2:ℝ) * (3/4)^16)^n ≤ 1 :=
    pow_le_one n (by norm_num) (by norm_num)
  nlinarith

lemma tail (r : ℕ) : ∑ i ∈ range r, (1/16:ℝ)^(i+1) ≤ 1/8 := by
  have t : 15 * (∑ i ∈ range r, (1/16:ℝ)^(i+1)) + (1/16:ℝ)^r = 1 := by
    induction r with
    | zero => norm_num
    | succ r ih => rw [sum_range_succ,pow_succ]; linarith
  linarith [show (0:ℝ) ≤ (1/16:ℝ)^r by positivity]

lemma count_union {S : Type} [Fintype S] [Nonempty S] [Fintype X] {n d r : ℕ}
    (hx : Fintype.card X ≤ 2^n) (hd : d = 16*(n+1)) (E : Finset X → S → Prop)
    (fixed : ∀ J : Finset X, J.card ≤ r → prob (E J) ≤ (3/4)^(d*J.card)) :
    prob (fun s => ∃ J : Finset X, 0 < J.card ∧ J.card ≤ r ∧ E J s) ≤ 1/8 := by
  let F (i : ℕ) (s : S) := ∃ J ∈ powersetCard (i+1) (univ : Finset X), E J s
  refine (prob_union (range r) F ?_).trans ((sum_le_sum ?_).trans (tail r))
  · rintro s ⟨J,pos,le,j⟩
    exact ⟨J.card-1,mem_range.mpr (by omega),J,mem_powersetCard.mpr
      ⟨subset_univ _,by omega⟩,j⟩
  intro i hi
  have hr := mem_range.mp hi
  let W := powersetCard (i+1) (univ : Finset X)
  refine (prob_union W E (fun _ h => h)).trans ?_
  calc ∑ J ∈ W, prob (E J)
    _ ≤ ∑ _J ∈ W, ((3/4:ℝ)^d)^(i+1) := by
      apply sum_le_sum
      intro J hj
      have e := (mem_powersetCard.mp hj).2
      simpa only [e,pow_mul] using fixed J (by omega)
    _ = W.card * (((3/4:ℝ)^d)^(i+1)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((2:ℝ)^n)^(i+1) * (((3/4:ℝ)^d)^(i+1)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have e : W.card ≤ (2^n)^(i+1) := by
        rw [card_powersetCard,card_univ]
        exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hx _)
      exact_mod_cast e
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left (by positivity) (decay hd) _

lemma one_tail {N L : ℕ} (large : 64 ≤ L) (size : N^32 ≤ 2^L)
    {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 19/20) : (N:ℝ) * p^L ≤ 1/4 := by
  have a : (N:ℝ)^32 ≤ 2^L := by exact_mod_cast size
  have b : 2*p^32 ≤ 1/2 := by
    have c := pow_le_pow_left hp h 32
    exact (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)
  apply le_of_pow_le_pow_left (n := 32) (by decide) (by norm_num)
  rw [mul_pow,← pow_mul,Nat.mul_comm L,pow_mul]
  apply (mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ) ≤ (p^32)^L)).trans
  rw [← mul_pow]
  apply (pow_le_pow_left (by positivity) b L).trans
  apply (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) large).trans
  norm_num

lemma slack {N L : ℕ} (large : 64 ≤ L) (size : N^32 ≤ 2^L) :
    (1:ℝ)/8 + N * ((7/8)^L + (127/128)^(8*L)) < 1 := by
  rw [mul_add,pow_mul]
  have a := one_tail large size (p := 7/8) (by norm_num) (by norm_num)
  have b := one_tail large size (p := (127/128)^8) (by norm_num) (by norm_num)
  linarith
end Pub49
