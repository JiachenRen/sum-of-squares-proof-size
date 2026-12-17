import Pub49Product
open Finset Polynomial
noncomputable section
namespace Pub49.Fast
variable {t : ℕ}

lemma partial_product (A : Prog (@ports t) Unit) (T : Finset (ℕ × ℕ)) :
    ∃ Z, Grows A Z (T.card*5) ∧ Z.Has (fun _ a =>
      asBit (∑ j ∈ T, a.1.val.coeff j.1 * a.2.val.coeff j.2)) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [sum_empty,card_empty,zero_mul]
    exact ⟨A,idle A,.bit (fun _ => asBit 0)⟩
  | @insert i T hi ih =>
    obtain ⟨B,ab,hb⟩ := ih
    have l : B.Has (fun _ a => digit a.1.val i.1) := by
      by_cases h : i.1 < t
      · exact Raw.var (input:=@ports t) (.inl ⟨i.1,h⟩)
      · have e (a : Args t) : digit a.1.val i.1 = false :=
          digit_zero (a.1.property.trans_le (not_lt.mp h))
        simp only [e]; exact .bit (fun _ => false)
    have r : B.Has (fun _ a => digit a.2.val i.2) := by
      by_cases h : i.2 < t
      · exact Raw.var (input:=@ports t) (.inr ⟨i.2,h⟩)
      · have e (a : Args t) : digit a.2.val i.2 = false :=
          digit_zero (a.2.property.trans_le (not_lt.mp h))
        simp only [e]; exact .bit (fun _ => false)
    obtain ⟨C,bc,hc⟩ := append .conj l r
    obtain ⟨Z,cz,out⟩ := exclusive hc (bc.keep hb)
    refine ⟨Z,((ab.plus bc).plus cz).up (by rw [card_insert_of_not_mem hi]; omega),?_⟩
    have law : ∀ a b c : ZMod 2,
        asBit (a*b+c) = xor (Op.conj.eval (asBit a) (asBit b)) (asBit c) := by decide
    simp only [sum_insert hi,law]; exact out

/-- A fully internal fallback. It suffices for the s^(1-epsilon) exponent
    at large polynomial budgets, with no arithmetic complexity input. -/
theorem elementary : Convolution (fun t => 20*t^2) := by
  intro t _
  let A := Prog.empty (@ports t) Unit
  let P := fun (B : Prog (@ports t) Unit) (i : Fin (2*t)) =>
    B.Has (fun _ a => digit (a.1.val * a.2.val) i.val)
  have mono : ∀ {B Z : Prog (@ports t) Unit} {c}, Grows B Z c → ∀ i, P B i → P Z i :=
    fun h _ ready => h.keep ready
  obtain ⟨Z,g,h⟩ := assemble (A:=A) (b:=2*t*5) univ P mono (by
    intro B _ i _
    obtain ⟨Z,g,h⟩ := partial_product B (antidiagonal i.val)
    refine ⟨Z,g.up (by rw [Finset.Nat.card_antidiagonal]; omega),?_⟩
    simp only [P,digit,coeff_mul]; exact h)
  refine ⟨Z,g.bound.trans ?_,fun i => h i (mem_univ _)⟩
  simp only [A,Prog.empty_len,card_univ,Fintype.card_fin,zero_add]; exact le_of_eq (by ring)
end Pub49.Fast
