import Pub49Theorem
open Finset
noncomputable section
namespace Pub49
variable {V : Type} [DecidableEq V]

/-- Literal occurrences in the written certificate. Repetitions and
    simultaneous occurrences of a variable and its complement are allowed. -/
abbrev Written (V : Type) := List (ℝ × List (V × Bool))
omit [DecidableEq V] in
lemma val_empty : val (∅ : Mon V) = 1 := by ext; simp [val]

def monomial (m : List (V × Bool)) (z : Cube V) : ℝ :=
  (m.map fun l => lit l (z l.1)).prod
lemma discard_repeats (m : List (V × Bool)) (z : Cube V) :
    monomial m z = val m.toFinset z := by
  induction m with
  | nil => simp [monomial,val]
  | cons l m ih =>
    have e : monomial (l::m) z = lit l (z l.1) * monomial m z := by simp [monomial]
    rw [e,ih,List.toFinset_cons]
    by_cases h : l ∈ m.toFinset
    · rw [insert_eq_of_mem h]
      by_cases u : z l.1 = l.2
      · simp [lit,u]
      · have t : val m.toFinset z = 0 := prod_eq_zero h (by simp [lit,u])
        rw [t,mul_zero]
    · unfold val; rw [prod_insert h]

def writtenEval (L : Written V) (z : Cube V) :=
  (L.map fun t => t.1 * monomial t.2 z).sum

def PolynomialOf (L : Written V) : Poly V :=
  ⟨(L.map fun t => t.2.toFinset).toFinset, fun m =>
    (L.map fun t => if t.2.toFinset = m then t.1 else 0).sum⟩

lemma collect_terms (L : Written V) (z : Cube V) (S : Finset (Mon V))
    (h : ∀ t ∈ L, t.2.toFinset ∈ S) :
    ∑ m ∈ S, (PolynomialOf L).coeff m * val m z = writtenEval L z := by
  induction L with
  | nil => simp [PolynomialOf,writtenEval]
  | cons t L ih =>
    have e (m : Mon V) : (PolynomialOf (t::L)).coeff m =
        (if t.2.toFinset = m then t.1 else 0) + (PolynomialOf L).coeff m :=
      by simp [PolynomialOf]
    have h' : ∀ u ∈ L, u.2.toFinset ∈ S := fun u hu => h u (by simp [hu])
    simp_rw [e,add_mul,sum_add_distrib,ih h',ite_mul,zero_mul]
    rw [sum_ite_eq,if_pos (h t (by simp))]
    simp [writtenEval,discard_repeats]
lemma normalized (L : Written V) (z : Cube V) :
    (PolynomialOf L).eval z = writtenEval L z := by
  apply collect_terms
  intro t h
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,h,rfl⟩)
lemma written_length (L : Written V) : (PolynomialOf L).terms.card ≤ L.length := by
  simpa [PolynomialOf] using (List.toFinset_card_le (l := L.map fun t => t.2.toFinset))

variable {X N P Q : Type} [DecidableEq X] [DecidableEq N] [Fintype P] [Fintype Q]
theorem written_bound {g r : ℕ} {input : X → N → Bool} {f : X → Bool}
    (h : Hard input f g r) (ps : P → Fn (Var N X g)) (given : ∀ i, Equation input f g (ps i))
    (a : P → Written (Var N X g)) (b : Q → Written (Var N X g))
    (ident : ∀ z, (-1:ℝ) = (∑ i, writtenEval (a i) z * ps i z) +
      ∑ j, writtenEval (b j) z * writtenEval (b j) z) :
    2^(r/1024) < ((∑ i, (a i).length) + ∑ j, (b j).length)^32 := by
  let p : Refutation ps Q := ⟨fun i => PolynomialOf (a i),fun j => PolynomialOf (b j),
    fun z => by simpa only [normalized] using ident z⟩
  exact (h ps given p).trans_le (Nat.pow_le_pow_left
    (Nat.add_le_add (sum_le_sum fun _ _ => written_length _) (sum_le_sum fun _ _ => written_length _)) _)
end Pub49
