import Pub49Exponential
open Filter Finset
noncomputable section
namespace Pub49.Fast

lemma high_budget {s n r : ℕ} {ε : ℝ} (hs : 2 ≤ s) (hn : (n:ℝ) ≤ (s:ℝ)^(ε/4))
    (hr : (r:ℝ) ≤ (s:ℝ)^(1-ε)) (he : 0 < ε)
    (logsmall : 12000 * lg s ≤ (s:ℝ)^(ε/4)) :
    16000000*r*(base n r)^2 ≤ s := by
  have s2 : (2:ℝ) ≤ s := by exact_mod_cast hs
  have sp : 0 < (s:ℝ) := by linarith
  have rs : r ≤ s := by
    have m := hr.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (show 1-ε ≤ 1 by linarith))
    rw [Real.rpow_one] at m; exact_mod_cast m
  have a : (ell (2*r):ℝ) ≤ 3 * lg s := by
    have l : (ell (2*r):ℝ) ≤ ell (2*s) := by exact_mod_cast ell_mono (by omega : 2*r ≤ 2*s)
    have e := l.trans (ell_upper (by omega))
    push_cast at e
    rw [lg_mul (by norm_num) sp,lg_two] at e
    linarith [lg_ge s2]
  have b : 4000 * (base n r:ℝ) ≤ (s:ℝ)^(ε/2) := by
    have l : 4000 * (ell (2*r):ℝ) ≤ (s:ℝ)^(ε/4) := by linarith
    have d := mul_le_mul hn l (by positivity) (by positivity)
    rw [← Real.rpow_add sp,show ε/4+ε/4 = ε/2 by ring] at d
    unfold base; push_cast; linarith
  have sq := pow_le_pow_left (by positivity) b 2
  rw [← Real.rpow_mul_natCast sp.le] at sq
  norm_num at sq
  have t := mul_le_mul hr sq (sq_nonneg _) (by positivity)
  rw [← Real.rpow_add sp,sub_add_cancel,Real.rpow_one] at t
  have out : 16000000*(r:ℝ)*(base n r:ℝ)^2 ≤ s := by linarith
  exact_mod_cast out

/-- The near-exponential conclusion holds even using the elementary
    multiplier. Both the budget exponent and the threshold are uniform
    in the row set, target table and refutation. -/
theorem near_exponential (ε : ℝ) (he : 0 < ε) (he' : ε < 1) :
    ∃ a : ℕ, 0 < a ∧ ∀ᶠ s : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → n^a ≤ s →
      Exponential n s (rate * (s:ℝ)^(1-ε)) := by
  obtain ⟨a,ha⟩ := exists_nat_gt (4/ε)
  have ap : 0 < (a:ℝ) := lt_trans (by positivity) ha
  have big : 1 ≤ (a:ℝ)*(ε/4) := by
    rw [div_lt_iff he] at ha; linarith
  refine ⟨a,by exact_mod_cast ap,?_⟩
  have pow := (tendsto_rpow_atTop (show 0 < 1-ε by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 2,small_log (a:=ε/4) (C:=12000)
      (by positivity) (by norm_num),pow.eventually (eventually_ge_atTop 65536)]
    with s hs logsmall far
  intro n hn hns
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h : (n:ℝ) ≤ (s:ℝ)^(ε/4) := by
    have t := Real.rpow_le_rpow_of_exponent_le np big
    rw [Real.rpow_one,Real.rpow_mul (by linarith),Real.rpow_natCast] at t
    exact t.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hns) (by positivity))
  obtain ⟨hr,le,round⟩ := rounding (show 65536 ≤ (s:ℝ)^(1-ε) from far)
  apply exponential hr round
  intro J f
  exact @unconditional n _ s hn hr (high_budget hs h le he logsmall) J f
end Pub49.Fast
