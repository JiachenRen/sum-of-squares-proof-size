import Pub49Scale
open Filter Finset
noncomputable section
namespace Pub49.Fast

/-- For any real k > 1, choose the exponent parameter by rounding down.
    All sets and target tables share the same constant and threshold. -/
theorem fixed_power {m : ℕ} (fast : FastProduct m) (k : ℝ) (hk : 1 < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, Exponential n ⌈(n:ℝ)^k⌉₊
      (c * (n:ℝ)^(k-1) / ((lg n)^2 * lg (lg n))) := by
  let A : ℝ := ((factor m+17000 : ℕ) : ℝ)
  let C : ℝ := 1 + A*18*coefficient k
  have ap : 0 < A := by dsimp [A]; positivity
  have kp : 0 < coefficient k := by
    unfold coefficient; have : 0 < k := by linarith
    positivity
  have cp : 0 < C := by dsimp only [C]; positivity
  have c1 : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨rate/C,div_pos rate_pos cp,?_⟩
  filter_upwards [eventually_ge_atTop 2,big_log (k+5),
    low_overhead (a:=k-1) (C:=65536*C) (by linarith) (by positivity)] with n hn far l
  have np : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have pos : 0 < (n:ℝ) := by linarith
  have lp : 2 ≤ lg n := by linarith
  have op : 1 ≤ overhead n :=
    one_le_mul_of_one_le_of_one_le (show 1 ≤ lg n ^ 2 by nlinarith) (lg_ge lp)
  let T := (n:ℝ)^(k-1)/(C*overhead n)
  have high : 65536 ≤ T := (le_div_iff₀ (by positivity : 0 < C*overhead n)).mpr
    (by rw [← mul_assoc]; exact l)
  obtain ⟨hr,le,round⟩ := rounding high
  have small : (⌊T⌋₊:ℝ) ≤ (n:ℝ)^k := by
    apply le.trans
    apply (div_le_self (by positivity : 0 ≤ (n:ℝ)^(k-1))
      (one_le_mul_of_one_le_of_one_le c1 op)).trans
    exact Real.rpow_le_rpow_of_exponent_le np (by linarith)
  have pay : (factor m+17000)*cost n ⌊T⌋₊ ≤ ⌈(n:ℝ)^k⌉₊ := by
    have rh : 1 ≤ ⌊T⌋₊ := by omega
    have a := compare_cost (show 1 ≤ n by omega) rh
    have b := poly_cost hk hn far rh small
    have q : (⌊T⌋₊:ℝ)* (C*overhead n) ≤ (n:ℝ)^(k-1) := (le_div_iff₀ (by positivity)).mp le
    have v : A * (cost n ⌊T⌋₊:ℝ) ≤ (⌈(n:ℝ)^k⌉₊:ℝ) := by
      calc
        _ ≤ A * (18 * (⌊T⌋₊ * (n:ℝ) * coefficient k * overhead n)) :=
          mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left b (by norm_num))) ap.le
        _ = (A*18*coefficient k) * (⌊T⌋₊ * overhead n * (n:ℝ)) := by ring
        _ ≤ C * (⌊T⌋₊ * overhead n * (n:ℝ)) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
        _ = (⌊T⌋₊ * (C*overhead n)) * (n:ℝ) := by ring
        _ ≤ (n:ℝ)^(k-1) * n := mul_le_mul_of_nonneg_right q pos.le
        _ = (n:ℝ)^k := by rw [← Real.rpow_add_one pos.ne',sub_add_cancel]
        _ ≤ _ := Nat.le_ceil _
    dsimp only [A] at v; exact_mod_cast v
  have e : rate/C * (n:ℝ)^(k-1) / ((lg n)^2 * lg (lg n)) = rate * T := by
    simp only [T,overhead,div_eq_mul_inv,mul_inv_rev]; ring
  rw [e]
  apply exponential hr round
  intro J f
  exact @sharp m fast n _ _ (by omega) hr pay J f
end Pub49.Fast
