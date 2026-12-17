import Pub49Moments
open Finset
open scoped symmDiff
noncomputable section
namespace Pub49
set_option linter.unusedSectionVars false
variable {I X : Type} [DecidableEq I] [DecidableEq X]

variable [Fintype I] {D r d : ℕ} {R : X → Finset I} (sig : X → Bool)

def pair (w : Finset I → ℝ) (f g : Fn I) : ℝ := phi w (f * g)
lemma pair_ch (w : Finset I → ℝ) (A B : Finset I) :
    pair w (ch A) (ch B) = w (A ∆ B) := by rw [pair, ← ch_xor, phi_ch]
lemma pair_flip (w : Finset I → ℝ) (f g : Fn I) : pair w f g = pair w g f := by
  unfold pair; rw [mul_comm]
lemma pair_add (w : Finset I → ℝ) (f g k : Fn I) :
    pair w f (g + k) = pair w f g + pair w f k := by
  unfold pair; rw [mul_add, phi_add]
lemma pair_scale (w : Finset I → ℝ) (c : ℝ) (f g : Fn I) :
    pair w f (fun y => c * g y) = c * pair w f g := by
  unfold pair
  rw [← phi_scale]
  congr 1; ext; simp only [Pi.mul_apply]; ring

namespace Expansion
variable (h : Expansion R r d)
include h
lemma decomp (budget : 16 * D ≤ r*d) {f g : Fn I} (hf : Low D f) (hg : Low D g) :
    pair (weight R sig r) f g =
      ∑ U, axis R sig r D U * pair (weight R sig r) (ch U) f * pair (weight R sig r) (ch U) g := by
  induction hf with
  | basis A ha =>
    induction hg with
    | basis B hb => simp only [pair_ch]; exact h.gram sig budget ha hb
    | add _ _ i j => simp only [pair_add, i, j, mul_add, sum_add_distrib]
    | scale c _ i =>
      simp only [pair_scale, i, mul_sum]
      apply sum_congr rfl; intros; ring
  | @add f g _ _ i j =>
    rw [pair_flip, pair_add, pair_flip _ _ f, pair_flip _ _ g, i, j]
    simp only [pair_add, mul_add, add_mul, sum_add_distrib]
  | @scale c f _ i =>
    rw [pair_flip, pair_scale, pair_flip _ _ f, i]
    simp only [pair_scale, mul_sum]
    apply sum_congr rfl; intros; ring

lemma psd (budget : 16 * D ≤ r*d) {f : Fn I} (hf : Low D f) :
    0 ≤ phi (weight R sig r) (f*f) := by
  rw [← pair, h.decomp sig budget hf hf]
  apply sum_nonneg
  intro U _
  rw [mul_assoc]
  apply mul_nonneg _ (mul_self_nonneg _)
  unfold axis
  split <;> norm_num

lemma shift (budget : 16 * D ≤ r*d) (room : d ≤ D) (hr : 2 ≤ r)
    {A : Finset I} (ha : A.card ≤ D) (x : X) :
    weight R sig r (A ∆ R x) = pm (sig x) * weight R sig r A := by
  have e : weight R sig r (R x) = pm (sig x) := by
    simpa [signs] using h.coeff sig (J := {x}) (by simp; omega)
  have nz : weight R sig r ((∅ : Finset I) ∆ R x) ≠ 0 := by
    change weight R sig r (⊥ ∆ R x) ≠ 0
    rw [bot_symmDiff, e]; cases sig x <;> norm_num [pm]
  have b := (h.small x).trans room
  by_cases az : weight R sig r (A ∆ ∅) ≠ 0
  · have a := h.chain sig budget ha (by simp) b az nz
    change weight R sig r (A ∆ R x) = weight R sig r (A ∆ ⊥) * weight R sig r (⊥ ∆ R x) at a
    rw [symmDiff_bot, bot_symmDiff,e,mul_comm] at a
    exact a
  · change ¬weight R sig r (A ∆ ⊥) ≠ 0 at az
    rw [symmDiff_bot, not_not] at az
    rw [az, mul_zero]
    by_contra n
    have z : weight R sig r (R x ∆ ∅) ≠ 0 := by rw [symmDiff_comm]; exact nz
    have a := h.chain sig budget ha b (by simp) n z
    change weight R sig r (A ∆ ⊥) = _ at a
    rw [symmDiff_bot, az] at a
    exact mul_ne_zero n z a.symm

lemma translate (budget : 16 * D ≤ r*d) (room : d ≤ D) (hr : 2 ≤ r)
    {f : Fn I} (hf : Low D f) (x : X) :
    pair (weight R sig r) (ch (R x)) f = pm (sig x) * phi (weight R sig r) f := by
  induction hf with
  | basis A ha => rw [pair_ch, phi_ch, symmDiff_comm, h.shift sig budget room hr ha]
  | add _ _ i j => rw [pair_add, i, j, phi_add, mul_add]
  | scale c _ i => rw [pair_scale, i, phi_scale]; ring
end Expansion

/-- Pointwise zero or a constant multiple of a signed parity error. -/
def ErrorForm (R : X → Finset I) (sig : X → Bool) (g : Fn I) : Prop :=
  g = 0 ∨ ∃ (x : X) (c : ℝ), ∀ y, g y = c * (ch (R x) y - pm (sig x))

lemma Expansion.annihilate (h : Expansion R r d) (budget : 16 * D ≤ r*d)
    (room : d ≤ D) (hr : 2 ≤ r) {f g : Fn I} (hf : Low D f) (hg : ErrorForm R sig g) :
    phi (weight R sig r) (f*g) = 0 := by
  rcases hg with e|⟨x,c,e⟩
  · rw [e, mul_zero]; simp [phi,avg]
  have a : f*g = (fun y => c * (ch (R x) * f) y) + (fun y => (-c * pm (sig x)) * f y) := by
    funext y; simp only [Pi.mul_apply, Pi.add_apply, e]; ring
  rw [a, phi_add, phi_scale, phi_scale, ← pair, h.translate sig budget room hr hf]
  ring

lemma phi_sum {T : Type} (w : Finset I → ℝ) (s : Finset T) (f : T → Fn I) :
    phi w (∑ i ∈ s, f i) = ∑ i ∈ s, phi w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phi,avg]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,phi_add,ih]

/-- Real multipliers, any number of squared polynomials, identities on the cube. -/
theorem Expansion.noSOS {P Q : Type} [Fintype P] [Fintype Q] (h : Expansion R r d)
    (budget : 16 * D ≤ r*d) (room : d ≤ D) (hr : 2 ≤ r)
    (a p : P → Fn I) (b : Q → Fn I)
    (ha : ∀ i, Low D (a i)) (hp : ∀ i, ErrorForm R sig (p i)) (hb : ∀ i, Low D (b i)) :
    (fun _ => (-1 : ℝ)) ≠ (∑ i, a i * p i) + ∑ j, b j * b j := by
  intro e
  have u : phi (weight R sig r) (fun _ => -1) = -1 := by
    have q := phi_scale (weight R sig r) (-1) (ch ∅)
    rw [phi_ch,h.unit] at q
    simpa using q
  rw [e, phi_add, phi_sum, phi_sum] at u
  have z : ∑ i, phi (weight R sig r) (a i * p i) = 0 :=
    sum_eq_zero (fun i _ => h.annihilate sig budget room hr (ha i) (hp i))
  have l : 0 ≤ ∑ j, phi (weight R sig r) (b j * b j) :=
    sum_nonneg (fun j _ => h.psd sig budget (hb j))
  linarith
end Pub49
