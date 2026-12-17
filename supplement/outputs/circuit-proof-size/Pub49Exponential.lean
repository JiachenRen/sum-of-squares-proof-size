import Pub49Sharp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Finset Filter Real
noncomputable section
namespace Pub49.Fast

/-- Uniform over all row subsets, all target tables and all certificates. -/
def Exponential (n g : ℕ) (E : ℝ) : Prop :=
  ∀ (J : Finset (Input n)) (f : Input n → Bool)
    {P Q : Type} [Fintype P] [Fintype Q] (ps : P → Fn (Var (Fin n) (Row J) g)),
    (∀ i, Equation (readRow J) (fun x => f x.val) g (ps i)) →
    ∀ p : Refutation ps Q, Real.exp E ≤ p.size

def rate := Real.log 2 / 131072
lemma rate_pos : 0 < rate := div_pos (Real.log_pos (by norm_num)) (by norm_num)

theorem exponential {n g r : ℕ} {T : ℝ} (hr : 65536 ≤ r) (round : T ≤ 2*(r:ℝ))
    (law : ∀ J : Finset (Input n), ∀ f : Input n → Bool,
      Hard (readRow J) (fun x => f x.val) g r) : Exponential n g (rate*T) := by
  intro J f P Q _ _ ps eq p
  have h := law J f ps eq p
  have hpos : 0 < p.size := Nat.pos_of_ne_zero (by intro e; rw [e] at h; simp at h)
  have hp : 0 < (p.size:ℝ) := by exact_mod_cast hpos
  have e : (2:ℝ)^(r/1024) ≤ (p.size:ℝ)^32 := by exact_mod_cast h.le
  have l := Real.log_le_log (by positivity) e
  rw [Real.log_pow,Real.log_pow] at l
  have a : (r:ℝ) ≤ 2048 * ((r/1024:ℕ):ℝ) := by
    exact_mod_cast (show r ≤ 2048*(r/1024) by omega)
  have b : T ≤ 4096*((r/1024:ℕ):ℝ) := by linarith
  have c := mul_le_mul_of_nonneg_left b (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  apply (Real.le_log_iff_exp_le hp).mp
  unfold rate
  norm_num at l
  linarith

lemma rounding {T : ℝ} (h : 65536 ≤ T) :
    65536 ≤ ⌊T⌋₊ ∧ (⌊T⌋₊ : ℝ) ≤ T ∧ T ≤ 2*(⌊T⌋₊ : ℝ) := by
  have e := Nat.lt_floor_add_one T
  exact ⟨Nat.le_floor (by norm_num; exact h),Nat.floor_le (by linarith),by linarith⟩

def lg (x : ℝ) := Real.log x / Real.log 2
lemma logtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
lemma lg_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx h) logtwo.le
lemma lg_two : lg 2 = 1 := div_self logtwo.ne'
lemma lg_ge {x : ℝ} (hx : 2 ≤ x) : 1 ≤ lg x := lg_two ▸ lg_mono (by norm_num : (0:ℝ)<2) hx
lemma lg_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : lg (x*y) = lg x + lg y := by
  unfold lg; rw [Real.log_mul hx.ne' hy.ne',add_div]
lemma lg_pow (x : ℝ) (i : ℕ) : lg (x^i) = i * lg x := by
  unfold lg; rw [Real.log_pow,mul_div_assoc]
lemma lg_rpow {x : ℝ} (hx : 0 < x) (a : ℝ) : lg (x^a) = a * lg x := by
  unfold lg; rw [Real.log_rpow hx,mul_div_assoc]
lemma ell_upper {t : ℕ} (ht : 0 < t) : (ell t:ℝ) ≤ 1 + lg t := by
  have e : (2:ℝ) ^ Nat.log 2 t ≤ (t:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 ht.ne'
  have a := lg_mono (by positivity) e
  rw [lg_pow,lg_two,mul_one] at a
  simpa only [ell,Nat.cast_add,Nat.cast_one] using add_le_add_left a 1

lemma small_log {a C : ℝ} (ha : 0 < a) (hc : 0 < C) :
    ∀ᶠ s : ℕ in atTop, C * lg s ≤ (s:ℝ)^a := by
  have h := (isLittleO_log_rpow_atTop ha).bound (div_pos logtwo hc)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1]
    with s e hs
  have p : (1:ℝ) ≤ s := by exact_mod_cast hs
  have q : 0 < (s:ℝ) := by linarith
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg p),
    abs_of_pos (Real.rpow_pos_of_pos q a)] at e
  unfold lg
  rw [← mul_div_assoc,div_le_iff₀ logtwo]
  rw [div_mul_eq_mul_div,le_div_iff₀ hc] at e
  linarith
end Pub49.Fast
