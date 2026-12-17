import Pub49Paper
open Filter Finset
noncomputable section
namespace Pub49.Fast

def overhead (n : ℕ) : ℝ := (lg n)^2 * lg (lg n)
def coefficient (k : ℝ) := (k+1)*(k+5)*2

lemma lg_linear {r : ℕ} (hr : 1 ≤ r) : lg (2*r) ≤ 3*(r:ℝ) := by
  have h : (2:ℝ)*r ≤ 2^ell (2*r) := by
    exact_mod_cast (show 2*r ≤ 2^ell (2*r) by
      unfold ell; rw [add_comm]; exact (Nat.lt_pow_succ_log_self (by decide) _).le)
  have a := lg_mono (by positivity) h
  rw [lg_pow,lg_two,mul_one] at a
  apply a.trans
  exact_mod_cast (show ell (2*r) ≤ 3*r by unfold ell; have := Nat.log_le_self 2 (2*r); omega)

/-- Cost at every r up to n^k. The coefficient is independent of n. -/
lemma poly_cost {n r : ℕ} {k : ℝ} (hk : 1 < k) (hn : 2 ≤ n)
    (far : k+5 ≤ lg n) (hr : 1 ≤ r) (small : (r:ℝ) ≤ (n:ℝ)^k) :
    paperCost n r ≤ r * n * coefficient k * overhead n := by
  let B := (n:ℝ)*lg (2*r)
  have np : (2:ℝ) ≤ n := by exact_mod_cast hn
  have rp : (1:ℝ) ≤ r := by exact_mod_cast hr
  have p : 0 < (n:ℝ) := by linarith
  have t : 0 < (r:ℝ) := by linarith
  have lower : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith) (lg_ge (by linarith))
  have upper : B ≤ n * ((k+1)*lg n) := by
    have a := lg_mono t small
    rw [lg_rpow p] at a
    dsimp only [B]; rw [lg_mul (by norm_num) t,lg_two]
    apply mul_le_mul_of_nonneg_left _ p.le; linarith
  have m : lg (4*B) ≤ (k+5)*lg n := by
    have u : 4*B ≤ 2^4 * ((n:ℝ)*(n:ℝ)^k) := by
      have m := mul_le_mul_of_nonneg_left ((lg_linear hr).trans (mul_le_mul_of_nonneg_left
        small (by norm_num : (0:ℝ) ≤ 3))) p.le
      dsimp only [B]
      linarith [show 0 ≤ (n:ℝ)*(n:ℝ)^k by positivity]
    have a := lg_mono (by positivity) u
    rw [lg_mul (by norm_num : (0:ℝ) < 2^4) (by positivity),lg_pow,lg_two,
        lg_mul p (by positivity),lg_rpow p] at a
    norm_num at a; linarith
  have mid : lg (2*B) ≤ (k+5)*lg n := (lg_mono (by positivity) (by linarith : 2*B ≤ 4*B)).trans m
  have four : 2 ≤ lg (4*B) := log_four.ge.trans (lg_mono (by norm_num) (by linarith))
  have top : lg (lg (4*B)) ≤ 2*lg (lg n) := by
    have e : lg (4*B) ≤ lg n ^ 2 := m.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right far (by linarith))
    have z := lg_mono (by linarith) e
    rw [lg_pow] at z; norm_num at z; exact z
  have b₁ := mul_le_mul_of_nonneg_left upper t.le
  have b₂ := mul_le_mul b₁ mid (by linarith [lg_ge (show 2 ≤ 2*B by linarith)])
    ((show (0:ℝ) ≤ r*B by positivity).trans b₁)
  have b₃ := mul_le_mul b₂ top (by linarith [lg_ge four])
    ((show (0:ℝ) ≤ r*B*lg (2*B) from mul_nonneg (by positivity)
      (by linarith [lg_ge (show 2 ≤ 2*B by linarith)])).trans b₂)
  apply b₃.trans
  unfold coefficient overhead
  exact le_of_eq (by ring)

lemma big_log (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ lg n := by
  have t := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [t.eventually (eventually_ge_atTop (C*Real.log 2))] with n h
  exact (le_div_iff₀ logtwo).mpr h

lemma low_overhead {a C : ℝ} (ha : 0 < a) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * overhead n ≤ (n:ℝ)^a := by
  have h : 0 < C/Real.log 2 := div_pos hc logtwo
  filter_upwards [big_log 2,small_log (a:=a/3) (by positivity) h,
    small_log (a:=a/3) (C:=1) (by positivity) (by norm_num),eventually_ge_atTop 2] with n l e g hn
  have np : 0 < (n:ℝ) := by positivity
  have lp : 0 < lg n := by linarith
  have log' : C * lg (lg n) ≤ (n:ℝ)^(a/3) := by
    apply le_trans _ e
    rw [div_mul_eq_mul_div]
    change C * (Real.log (lg n)/Real.log 2) ≤ _
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.log_le_self lp.le) hc.le) logtwo.le
  rw [one_mul] at g
  have u := mul_le_mul (pow_le_pow_left lp.le g 2) log'
    (mul_nonneg hc.le (by linarith [lg_ge l])) (by positivity)
  rw [← Real.rpow_mul_natCast np.le,← Real.rpow_add np] at u
  norm_num at u
  rw [show a/3*2+a/3 = a by ring] at u
  unfold overhead; linarith
end Pub49.Fast
