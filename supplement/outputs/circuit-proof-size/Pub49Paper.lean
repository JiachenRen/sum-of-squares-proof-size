import Pub49Exponential
open Finset
noncomputable section
namespace Pub49.Fast

/-- The real-valued budget function in the manuscript, with base-two logarithms. -/
def paperCost (n r : ℕ) : ℝ :=
  let B := (n:ℝ)*lg (2*r)
  r * B * lg (2*B) * lg (lg (4*B))

lemma log_four : lg 4 = 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num,lg_pow,lg_two]; norm_num

lemma ell_double {t : ℕ} {y : ℝ} (ht : 0 < t) (hy : 0 < y) (h : (t:ℝ) ≤ 2*y) :
    (ell t:ℝ) ≤ 2 + lg y := by
  have a := (ell_upper ht).trans (add_le_add_left (lg_mono (by positivity) h) 1)
  rw [lg_mul (by norm_num) hy,lg_two] at a
  linarith

theorem compare_cost {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (cost n r:ℝ) ≤ 18 * paperCost n r := by
  let B := (n:ℝ)*lg (2*r)
  let b := base n r
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have rp : (1:ℝ) ≤ r := by exact_mod_cast hr
  have rg := lg_ge (by linarith : (2:ℝ) ≤ 2*r)
  have bp : 0 < b := hn.trans (base_ge n r)
  have lower : 1 ≤ B := one_le_mul_of_one_le_of_one_le np rg
  have bound : (b:ℝ) ≤ 2*B := by
    have e := ell_upper (show 0 < 2*r by omega)
    push_cast at e
    have z : (ell (2*r):ℝ) ≤ 2 * lg (2*r) := by linarith
    dsimp only [b,base,B]
    rw [Nat.cast_mul,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left z (by positivity)
  have m : (ell (2*b):ℝ) ≤ 3 * lg (2*B) := by
    have e := ell_double (show 0 < 2*b by omega) (show 0 < 2*B by positivity)
      (by push_cast; linarith)
    linarith [lg_ge (show 2 ≤ 2*B by linarith)]
  have four : 2 ≤ lg (4*B) := log_four.ge.trans (lg_mono (by norm_num) (by linarith))
  have top : (ell (4*b):ℝ) ≤ 2 * lg (4*B) := by
    have e := ell_double (show 0 < 4*b by omega) (show 0 < 4*B by positivity)
      (by push_cast; linarith)
    linarith
  have q : (ell (ell (4*b)):ℝ) ≤ 3 * lg (lg (4*B)) := by
    have e := ell_double (ell_pos _) (by linarith) top
    linarith [lg_ge four]
  rw [cost_eq]
  change ((r * (b * ell (2*b) * ell (ell (4*b))) : ℕ) : ℝ) ≤
    18 * (r * B * lg (2*B) * lg (lg (4*B)))
  push_cast
  have a := mul_le_mul bound m (by positivity) (by positivity)
  have e := mul_le_mul a q (by positivity) ((by positivity : (0:ℝ) ≤ b * (ell (2*b):ℝ)).trans a)
  apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (r:ℝ))).trans
  exact le_of_eq (by ring)

/-- Same budget function and exponent as Theorem 1, for real logarithms. -/
theorem paper_bound {k : ℕ} (fast : FastProduct k) (n r s : ℕ)
    (hn : 1 ≤ n) (hr : 65536 ≤ r)
    (size : (((factor k+17000:ℕ):ℝ)*18) * paperCost n r ≤ s)
    (J : Finset (Input n)) (f : Input n → Bool)
    {P Q : Type} [Fintype P] [Fintype Q] (ps : P → Fn (Var (Fin n) (Row J) s))
    (eq : ∀ i, Equation (readRow J) (fun x => f x.val) s (ps i))
    (p : Refutation ps Q) : (2:ℝ)^(((r/1024:ℕ):ℝ)/32) ≤ p.size := by
  have budget : (factor k + 17000)*cost n r ≤ s := by
    have h := mul_le_mul_of_nonneg_left (compare_cost hn (show 1 ≤ r by omega))
      (Nat.cast_nonneg (α:=ℝ) (factor k+17000))
    rw [← mul_assoc] at h
    exact_mod_cast h.trans size
  have h := sharp fast n r s hn hr budget J f ps eq p
  have hpos : 0 < p.size := Nat.pos_of_ne_zero (by intro e; rw [e] at h; simp at h)
  have hp : 0 < (p.size:ℝ) := by exact_mod_cast hpos
  have e : (2:ℝ)^(r/1024) ≤ (p.size:ℝ)^32 := by exact_mod_cast h.le
  have l := Real.log_le_log (by positivity) e
  rw [Real.log_pow,Real.log_pow] at l
  norm_num at l
  apply (Real.rpow_le_iff_le_log (by norm_num : (0:ℝ)<2) hp).mpr
  linarith
end Pub49.Fast
