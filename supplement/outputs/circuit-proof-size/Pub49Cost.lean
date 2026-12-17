import Pub49Sampler
import Pub49Elementary
open Finset
noncomputable section
namespace Pub49.Fast

def ell (x : ℕ) := 1 + Nat.log 2 x
def base (n r : ℕ) := n * ell (2*r)
def widthBits (r : ℕ) := ell (64*r)
def sections (n : ℕ) := 16*(n+1)
def fieldSize (n r : ℕ) := width (sections n) (widthBits r)
def expense (charge : ℕ → ℕ) (n r : ℕ) :=
  samplerCost charge r (sections n) (widthBits r)

variable {x y n r k : ℕ}
lemma ell_pos (x : ℕ) : 0 < ell x := by unfold ell; omega
lemma ell_mono (h : x ≤ y) : ell x ≤ ell y :=
  Nat.add_le_add_left (Nat.log_mono_right h) _
lemma ell_shift (a : ℕ) (hx : 0 < x) : ell (2^a*x) = ell x + a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ,mul_right_comm]
    unfold ell at *
    rw [Nat.log_mul_base (by decide) (by positivity)]
    omega
lemma ell_scale (a : ℕ) (hy : 0 < y) (h : x ≤ 2^a*y) :
    ell x ≤ (a+1)*ell y := by
  apply (ell_mono h).trans
  rw [ell_shift a hy,add_mul,one_mul,add_comm]
  exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left a (ell_pos y)) _
lemma addresses (hr : 0 < r) : 64*r ≤ 2^widthBits r ∧ 2^widthBits r ≤ 128*r := by
  unfold widthBits ell
  rw [add_comm 1]
  constructor
  · exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  · rw [pow_succ]; have := Nat.pow_log_le_self 2 (show 64*r ≠ 0 by omega); omega
lemma section_bound (hn : 0 < n) : sections n ≤ 32*n := by unfold sections; omega
lemma base_ge (n r : ℕ) : n ≤ base n r := by
  simpa [base] using Nat.mul_le_mul_left n (ell_pos (2*r))
lemma field_fit (n r : ℕ) : n ≤ fieldSize n r := by
  unfold fieldSize sections width; omega
lemma field_bound (hn : 0 < n) (hr : 0 < r) : 2 * fieldSize n r ≤ 512 * base n r := by
  have w : widthBits r ≤ 6 * ell (2*r) :=
    ell_scale 5 (by omega) (by norm_num; omega)
  have e := Nat.mul_le_mul (section_bound hn) w
  have m : 32*n*(6*ell (2*r)) = 192*base n r := by unfold base; ring
  rw [m] at e
  have := section_bound hn
  have := base_ge n r
  unfold fieldSize width; omega

lemma word_scale (hy : 0 < y) (h : x ≤ 512*y) : wordCost x ≤ 51200*wordCost y := by
  have a : ell (2*x) ≤ 10 * ell (2*y) := ell_scale 9 (by omega) (by norm_num; omega)
  have b : ell (4*x) ≤ 10 * ell (4*y) := ell_scale 9 (by omega) (by norm_num; omega)
  have c : ell (ell (4*x)) ≤ 10 * ell (ell (4*y)) :=
    ell_scale 9 (ell_pos _) (by norm_num; omega)
  apply (Nat.mul_le_mul (Nat.mul_le_mul h a) c).trans
  change _ ≤ 51200*(y*ell (2*y)*ell (ell (4*y)))
  exact le_of_eq (by ring)
lemma word_ge (x : ℕ) : x ≤ wordCost x := by
  have h (y z : ℕ) : y ≤ y*ell z := by simpa using Nat.mul_le_mul_left y (ell_pos z)
  exact (h x (2*x)).trans (h _ (ell (4*x)))
lemma cost_eq (n r : ℕ) : cost n r = r * wordCost (base n r) := by
  simp only [cost,wordCost,base,ell,mul_assoc]

lemma expense_bound (charge : ℕ → ℕ) (hn : 0 < n) (hr : 0 < r) :
    expense charge n r ≤
      r * (3 * charge (2*fieldSize n r) + 15000*base n r) := by
  have hd : sections n * (3*(2^widthBits r-1)) ≤ 12288 * n * r := by
    apply (Nat.mul_le_mul (section_bound hn) (show 3*(2^widthBits r-1) ≤ 3*(128*r)
      by have := (addresses hr).2; omega)).trans
    exact le_of_eq (by ring)
  have hf : 8 * fieldSize n r ≤ 2048 * base n r := by have := field_bound hn hr; omega
  have e : 12288*n*r + 1 ≤ r * (12952*base n r) := by
    have h := Nat.mul_le_mul_right r (base_ge n r)
    have hpos : 0 < n*r := by positivity
    rw [mul_left_comm,mul_comm r]; rw [mul_assoc 12288]; omega
  change r * (3 * charge (2*fieldSize n r) + 8*fieldSize n r) +
    sections n * (3*(2^widthBits r-1)) + 1 ≤ _
  rw [add_assoc]
  apply (Nat.add_le_add (Nat.mul_le_mul_left r (Nat.add_le_add_left hf _))
    ((Nat.add_le_add_right hd 1).trans e)).trans
  exact le_of_eq (by ring)

def factor (k : ℕ) := 200000*(k+1)
lemma fast_expense (k : ℕ) (hn : 0 < n) (hr : 0 < r) :
    expense (fun t => k*wordCost t) n r ≤ factor k * cost n r := by
  apply (expense_bound _ hn hr).trans
  rw [cost_eq,mul_left_comm (factor k)]
  apply Nat.mul_le_mul_left
  have wp := word_scale (hn.trans_le (base_ge n r)) (field_bound hn hr)
  have := Nat.mul_le_mul_left k wp
  unfold factor
  nlinarith [word_ge (base n r)]

lemma elementary_expense (hn : 0 < n) (hr : 0 < r) :
    expense (fun t => 20*t^2) n r + 8500*(n+1)*r ≤ 16000000*r*(base n r)^2 := by
  have m := base_ge n r
  have g : base n r ≤ base n r ^ 2 := by nlinarith
  have sq := Nat.pow_le_pow_left (field_bound hn hr) 2
  have it : 3*(20*(2*fieldSize n r)^2) + 15000*base n r + 8500*(n+1)
      ≤ 16000000*(base n r)^2 := by nlinarith
  apply (Nat.add_le_add_right (expense_bound _ hn hr) _).trans
  rw [mul_comm (8500*(n+1)),← mul_add,mul_comm 16000000,mul_assoc]
  exact Nat.mul_le_mul_left r it
end Pub49.Fast
