import Pub49Cube
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
open Finset
open scoped symmDiff
noncomputable section
namespace Pub49
set_option linter.unusedSectionVars false
variable {I X : Type} [DecidableEq I] [DecidableEq X]

variable {S T : Type} [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]

def mean (f : S → ℝ) : ℝ := (∑ x, f x) / Fintype.card S
open Classical in
def mark (p : Prop) : ℝ := if p then 1 else 0
def prob (p : S → Prop) : ℝ := mean fun s => mark (p s)

@[simp] lemma mark_on {p : Prop} (hp : p) : mark p = 1 := by simp [mark,hp]
@[simp] lemma mark_off {p : Prop} (hp : ¬ p) : mark p = 0 := by simp [mark,hp]
lemma mark_nn (p : Prop) : 0 ≤ mark p := by unfold mark; split <;> norm_num
lemma mean_add (f g : S → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by simp [mean,sum_add_distrib,add_div]
lemma mean_mul (c : ℝ) (f : S → ℝ) : mean (fun x => c * f x) = c * mean f := by
  simp only [mean, ← mul_sum, mul_div_assoc]
lemma mean_const (a : ℝ) : mean (fun _ : S => a) = a := by
  have h : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero (α := S))
  simp [mean, mul_div_cancel_left₀ _ h]
lemma mean_mono {f g : S → ℝ} (h : ∀ s, f s ≤ g s) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)
lemma mean_bound {f : S → ℝ} {c : ℝ} (h : ∀ s, f s ≤ c) : mean f ≤ c :=
  (mean_mono (g := fun _ => c) h).trans (mean_const c).le
lemma mean_sum {U : Type} (A : Finset U) (f : U → S → ℝ) :
    mean (fun s => ∑ i ∈ A, f i s) = ∑ i ∈ A, mean (f i) := by
  simp only [mean, ← sum_div]; rw [sum_comm]
lemma mean_prod (f : S × T → ℝ) :
    mean f = mean fun s => mean fun t => f (s,t) := by
  simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div]
  ring
lemma prob_prod (P : S × T → Prop) :
    prob P = mean fun s => prob fun t => P (s,t) := mean_prod _
lemma prob_fst (P : S → Prop) :
    prob (fun t : S × T => P t.1) = prob P := by
  simp only [prob,mean_prod (S := S) (T := T), mean_const]
lemma prob_mono {P Q : S → Prop} (h : ∀ x, P x → Q x) : prob P ≤ prob Q := by
  apply mean_mono
  intro x
  by_cases e : P x
  · rw [mark_on e, mark_on (h x e)]
  · rw [mark_off e]; exact mark_nn _
lemma prob_pair {P Q W : S → Prop} (h : ∀ x, P x → Q x ∨ W x) :
    prob P ≤ prob Q + prob W := by
  unfold prob
  rw [← mean_add]
  apply mean_mono
  intro x
  by_cases e : P x
  · rw [mark_on e]
    rcases h x e with a|a
    · rw [mark_on a]; exact le_add_of_nonneg_right (mark_nn _)
    · rw [mark_on a]; exact le_add_of_nonneg_left (mark_nn _)
  · rw [mark_off e]; exact add_nonneg (mark_nn _) (mark_nn _)
lemma prob_empty {P : S → Prop} (h : ∀ s, ¬P s) : prob P = 0 := by
  unfold prob; simp only [mark_off (h _),mean_const]
lemma prob_union {U : Type} (A : Finset U) (E : U → S → Prop) {P : S → Prop}
    (h : ∀ x, P x → ∃ i ∈ A, E i x) :
    prob P ≤ ∑ i ∈ A, prob (E i) := by
  unfold prob
  rw [← mean_sum A (fun i s => mark (E i s))]
  apply mean_mono
  intro x
  by_cases e : P x
  · obtain ⟨i,hi,e'⟩ := h x e
    rw [mark_on e, ← mark_on e']
    exact single_le_sum (fun j _ => mark_nn (E j x)) hi
  · rw [mark_off e]; exact sum_nonneg (fun _ _ => mark_nn _)
lemma escape {P : S → Prop} (h : prob P < 1) : ∃ x, ¬P x := by
  by_contra! e
  simp only [prob,mark_on (e _),mean_const,lt_self_iff_false] at h

/-- Useful independence certificate. It specifies probabilities on rectangles only. -/
def IndependentTo (r : ℕ) (z : S → X → T) :=
  ∀ J : Finset X, J.card ≤ r → ∀ p : X → T → Prop,
    prob (fun s => ∀ x ∈ J, p x (z s x)) = ∏ x ∈ J, prob (p x)
lemma IndependentTo.bound {z : S → X → T} {r k : ℕ} (hz : IndependentTo r z)
    {P : S → Prop} {J : Finset X} (large : k ≤ J.card) (hk : k ≤ r)
    (p : X → T → Prop) {q : ℝ} (_hq : 0 ≤ q) (hp : ∀ x ∈ J, prob (p x) ≤ q)
    (imp : ∀ s, P s → ∀ x ∈ J, p x (z s x)) : prob P ≤ q^k := by
  obtain ⟨K,sub,size⟩ := exists_subset_card_eq large
  refine (prob_mono (Q := fun s => ∀ x ∈ K, p x (z s x))
    (fun s hs x hx => imp s hs x (sub hx))).trans ?_
  rw [hz K (by omega) p]
  apply (prod_le_prod (g := fun _ => q) (fun x _ =>
    div_nonneg (sum_nonneg fun _ _ => mark_nn _) (by positivity))
      (fun x hx => hp x (sub hx))).trans
  simp [size]


lemma mean_pi [Fintype I] (g : I → T → ℝ) :
    mean (fun f : I → T => ∏ i, g i (f i)) = ∏ i, mean (g i) := by
  simp only [mean, ← Fintype.prod_sum, prod_div_distrib, prod_const,
    card_univ, Fintype.card_fun, Nat.cast_pow]

lemma uniform_independent [Fintype I] (r : ℕ) :
    IndependentTo r (fun (z : I → T) i => z i) := by
  classical
  intro J _ p
  let g : I → T → ℝ := fun i x => if i ∈ J then mark (p i x) else 1
  have e (s : I → T) : mark (∀ i ∈ J, p i (s i)) = ∏ i, g i (s i) := by
    by_cases h : ∀ i ∈ J, p i (s i)
    · rw [mark_on h, eq_comm]
      apply prod_eq_one
      intro i _
      by_cases hi : i ∈ J
      · simp [g, hi, h i hi]
      · simp [g, hi]
    · rw [mark_off h, eq_comm]
      push_neg at h
      obtain ⟨i,hi,hp⟩ := h
      exact prod_eq_zero (mem_univ i) (by simp [g,hi,hp])
  unfold prob
  simp_rw [e]
  rw [mean_pi]
  have a : ∏ i ∈ J, mean (g i) = ∏ i, mean (g i) := by
    apply prod_subset (subset_univ J)
    intro i _ hi
    simp [g,hi,mean_const]
  rw [← a]
  apply prod_congr rfl
  intro i hi
  simp [g,hi]

lemma prob_not (p : S → Prop) : prob (fun s => ¬ p s) = 1 - prob p := by
  have a (s : S) : mark (¬ p s) + mark (p s) = 1 := by
    by_cases e : p s <;> simp [e]
  apply eq_sub_of_add_eq
  unfold prob
  rw [← mean_add]; simp only [a,mean_const]

lemma prob_eq [DecidableEq S] (s : S) : prob (fun t => t = s) = 1 / Fintype.card S := by
  classical
  unfold prob mean
  have e (t : S) : mark (t = s) = if t = s then (1 : ℝ) else 0 := by
    by_cases b : t = s <;> simp [b]
  simp [e]

end Pub49
