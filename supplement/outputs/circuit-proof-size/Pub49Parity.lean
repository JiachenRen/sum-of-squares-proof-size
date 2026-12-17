import Pub49Restriction
open Finset
open scoped symmDiff
noncomputable section
namespace Pub49
set_option linter.unusedSectionVars false
variable {I X : Type} [DecidableEq I] [DecidableEq X]

variable [Fintype I]

def par (A : Finset I) (y : Cube I) : Bool := decide (ch A y = -1)
lemma par_sign (A : Finset I) (y : Cube I) : pm (par A y) = ch A y := by
  have e : ch A y * ch A y = 1 :=
    squareProd (a := fun i => pm (y i)) (fun _ => pm_mul _)
  have h : (ch A y-1)*(ch A y+1) = 0 := by linarith
  rcases mul_eq_zero.mp h with b|b
  · have a : ch A y = 1 := by linarith
    norm_num [a,pm,par]
  · have a : ch A y = -1 := by linarith
    norm_num [a,pm,par]
lemma pm_inj {a b : Bool} (h : pm a = pm b) : a = b := by
  cases a <;> cases b <;> norm_num [pm] at *
lemma par_single (i : I) (y : Cube I) : par {i} y = y i := by
  apply pm_inj; rw [par_sign]; simp [ch]
lemma par_insert {i : I} {A : Finset I} (h : i ∉ A) (y : Cube I) :
    par (insert i A) y = xor (y i) (par A y) := by
  apply pm_inj; rw [pm_xor,par_sign,par_sign]; simp [ch,h]
lemma par_congr {A : Finset I} {y z : Cube I} (h : ∀ i ∈ A, y i = z i) :
    par A y = par A z := by
  apply pm_inj; rw [par_sign,par_sign]
  exact prod_congr rfl (fun i hi => congrArg pm (h i hi))
lemma match_sign (z b : Bool) : mark (z = b) = 1/2 + (pm b / 2) * pm z := by
  cases z <;> cases b <;> norm_num [mark,pm]

lemma fair (A : Finset I) (ha : A.Nonempty) (b : Bool) :
    prob (fun y => par A y = b) = 1/2 := by
  have e : mean (ch A) = 0 := (avg_ch _).trans (if_neg ha.ne_empty)
  unfold prob
  simp_rw [match_sign,par_sign]
  rw [mean_add,mean_const,mean_mul,e]
  ring

lemma joint (A B : Finset I) (ha : A.Nonempty) (hb : B.Nonempty) (h : A ≠ B)
    (a b : Bool) : prob (fun y => par A y = a ∧ par B y = b) = 1/4 := by
  have e (y : Cube I) : mark (par A y = a ∧ par B y = b) =
      1/4 + (pm a/4) * ch A y + (pm b/4) * ch B y +
        (pm a * pm b/4) * ch (A ∆ B) y := by
    have m (p q : Prop) : mark (p ∧ q) = mark p * mark q := by
      by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]
    rw [m,match_sign,match_sign,par_sign,par_sign,ch_xor,Pi.mul_apply]
    ring
  have ea : mean (ch A) = 0 := (avg_ch _).trans (if_neg ha.ne_empty)
  have eb : mean (ch B) = 0 := (avg_ch _).trans (if_neg hb.ne_empty)
  have ec : mean (ch (A ∆ B)) = 0 := (avg_ch _).trans (if_neg (mt symmDiff_eq_bot.mp h))
  unfold prob
  simp_rw [e]
  rw [mean_add,mean_add,mean_add,mean_mul,mean_mul,mean_mul,mean_const,ea,eb,ec]
  ring

/-- If the inactive copy is filled by uniform dummy leaves, the output of
    either polarity of any nonconstant two-input truth table can be killed. -/
def Balanced (g : Cube I → Bool) := ∀ b, 1/4 ≤ prob (fun w => g w = b)
lemma balanced_par {A : Finset I} (h : A.Nonempty) : Balanced (par A) := by
  intro b; rw [fair A h]; norm_num
lemma balanced_gate {A : Finset I} {i : I} (h : A.Nonempty) (hi : i ∉ A)
    (g : Bool → Bool → Bool) (onto : ∀ b, ∃ u v, g u v = b) :
    Balanced (fun y => g (y i) (par A y)) := by
  intro b
  obtain ⟨u,v,w⟩ := onto b
  have ne : ({i} : Finset I) ≠ A := by rintro rfl; simp at hi
  rw [← joint {i} A (by simp) h ne u v]
  apply prob_mono
  rintro y ⟨p,q⟩
  rw [par_single] at p
  exact (congrArg₂ g p q).trans w

abbrev Noise (K : Type) := Bool × Cube K
def misses (e : Bool) (g : Cube I → Bool) (b : Bool) (t : Noise I) :=
  t.1 = e ∨ g t.2 = b
lemma miss_cost (e : Bool) {g : Cube I → Bool} (h : Balanced g) (b : Bool) :
    prob (misses e g b) ≤ 7/8 := by
  have cover : prob (fun t : Noise I => t.1 = !e ∧ g t.2 = !b) ≤
      prob (fun t => ¬ misses e g b t) := by
    apply prob_mono
    rintro ⟨c,w⟩ ⟨u,v⟩
    simp only at u v
    simp [misses,u,v]
  rw [prob_not,prob_prod] at cover
  have z : prob (fun _ : Cube I => False) = 0 := prob_empty (by simp)
  have t := h (!b)
  change (mean fun s : Bool => prob fun w : Cube I => s = !e ∧ g w = !b) ≤ _ at cover
  conv_lhs at cover =>
    unfold mean
    rw [Fintype.sum_bool,Fintype.card_bool]
  cases e <;> simp only [Bool.not_true,Bool.not_false,Bool.true_eq_false,
    Bool.false_eq_true, false_and, true_and, z, Nat.cast_ofNat] at cover <;> linarith

end Pub49
