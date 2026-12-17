import Pub49Product
open Finset
noncomputable section
namespace Pub49.Fast
variable {N X S : Type} {input : X → N → Bool}
variable {F : Type} [Field F] {r b : ℕ}

def sample (a : Fin r → F) (x : F) := ∑ i, a i * x^i.val
lemma sample_add (a c : Fin r → F) (x : F) :
    sample (a+c) x = sample a x + sample c x := by
  simp [sample,add_mul,sum_add_distrib]

lemma horner (a : Fin (r+1) → F) (x : F) :
    sample a x = a 0 + sample (fun i : Fin r => a i.succ) x * x := by
  unfold sample
  rw [Fin.sum_univ_succ,sum_mul]
  simp [pow_succ,mul_assoc]

theorem sampled {charge : ℕ → ℕ} (W : Binary b F) (fast : Convolution charge)
    (A : Prog input S) (u : X → F) (ready : FieldWord W A (fun _ x => u x))
    (c : S → Fin r → F) :
    ∃ Z, Grows A Z (r * stageCost charge b) ∧
      FieldWord W Z (fun s x => sample (c s) (u x)) := by
  induction r with
  | zero =>
    refine ⟨A,by simpa using idle A,?_⟩
    intro i; simp [sample]
    exact .bit (fun _ => W.bits 0 i)
  | succ r ih =>
    obtain ⟨B,ab,hb⟩ := ih (fun s i => c s i.succ)
    obtain ⟨Z,bz,hz⟩ := field_step W fast hb
      (show FieldWord W B (fun _ x => u x) from fun i => ab.keep (ready i))
      (fun s => c s 0)
    refine ⟨Z,by rw [Nat.succ_mul]; exact ab.plus bz,?_⟩
    simp only [horner]; exact hz

variable {n : ℕ}
def encode (W : Binary b F) (J : Finset (Input n)) (x : Row J) : F :=
  W.bits.symm fun i => if h : i.val < n then x.val ⟨i.val,h⟩ else false

lemma encode_inj (W : Binary b F) (J : Finset (Input n)) (hn : n ≤ b) :
    Function.Injective (encode W J) := by
  intro x y e
  apply Subtype.ext
  funext i
  have eq := congrFun (congrArg W.bits e) ⟨i.val,i.isLt.trans_le hn⟩
  simpa [encode,i.isLt] using eq

lemma encode_ready (W : Binary b F) (J : Finset (Input n)) (A : Prog (readRow J) S) :
    FieldWord W A (fun _ x => encode W J x) := by
  intro i; simp only [encode,Equiv.apply_symm_apply]
  by_cases hi : i.val < n
  · simp only [dif_pos hi]; exact Raw.var (input:=readRow J) (⟨i.val,hi⟩ : Fin n)
  · simp only [dif_neg hi]; exact .bit (fun _ => false)

open Polynomial
/-- Every assignment on at most r distinct rows is the restriction of a
    polynomial with r coefficients. Works also on the empty set. -/
lemma interpolate [DecidableEq X] (u : X → F) (inj : Function.Injective u)
    (hr : 0 < r) (J : Finset X) (hj : J.card ≤ r) (v : X → F) :
    ∃ a : Fin r → F, ∀ t ∈ J, sample a (u t) = v t := by
  let p : Polynomial F := ∑ t ∈ J, C (v t) *
    ∏ i ∈ J.erase t, ((Polynomial.X - C (u i)) * C ((u t - u i)⁻¹))
  have deg : p.natDegree ≤ r-1 := by
    apply natDegree_sum_le_of_forall_le
    intro t ht
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    apply (natDegree_prod_le _ _).trans
    apply (sum_le_sum (g := fun _ => 1) ?_).trans
    · simp [card_erase_of_mem ht]; omega
    intro i _
    apply natDegree_mul_le.trans
    rw [natDegree_C,add_zero]
    exact natDegree_X_sub_C_le _
  refine ⟨fun i => p.coeff i.val,?_⟩
  intro t ht
  have eq := congrArg (fun z : Polynomial F => z.eval (u t))
    (p.as_sum_range' r (by omega))
  have e : sample (fun i : Fin r => p.coeff i.val) (u t) = p.eval (u t) := by
    rw [sample,Fin.sum_univ_eq_sum_range (fun j => p.coeff j * u t ^ j)]
    simpa only [eval_finset_sum,eval_monomial] using eq.symm
  rw [e]
  dsimp only [p]
  rw [eval_finset_sum,sum_eq_single t]
  · rw [eval_mul,eval_C,eval_prod,prod_eq_one,mul_one]
    intro i hi
    have n : u t - u i ≠ 0 := sub_ne_zero.mpr (fun a => (mem_erase.mp hi).1 (inj a.symm))
    rw [eval_mul,eval_sub,eval_X,eval_C,eval_C,mul_inv_cancel₀ n]
  · intro j _ ne
    rw [eval_mul,eval_prod,prod_eq_zero (mem_erase.mpr ⟨ne.symm,ht⟩),mul_zero]
    simp
  · exact fun n => False.elim (n ht)
end Pub49.Fast
