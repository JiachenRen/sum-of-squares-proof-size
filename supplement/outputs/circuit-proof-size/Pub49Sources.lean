import Pub49Table
open Finset
noncomputable section
namespace Pub49
set_option linter.unusedSectionVars false
variable {N X K B S : Type} [Fintype K] [DecidableEq K] [Nonempty B] [Fintype B] [DecidableEq B]
  [Fintype S] [Nonempty S] [DecidableEq X]
variable {E : Env N X K B S}

variable [DecidableEq N] {g : ℕ}
namespace Equation
variable (input : X → N → Bool) (f : X → Bool) (i : Fin g) (b : Bool)
/- Every actual structure equation in the circuit encoding is admitted by
   the stronger wiring rule. Unchosen sources still have valid indices. -/
lemma operations : Equation input f g (fun z =>
    bit (z (.op i .conj)) + bit (z (.op i .disj)) + bit (z (.op i .neg)) - 1) := by
  apply Equation.wiring
  intro l c out
  cases h : l.op i <;> simp [fill,bit,h]
lemma kinds : Equation input f g (fun z => bit (z (.src i b .fixed)) +
    bit (z (.src i b .input)) + bit (z (.src i b .back)) - 1) := by
  apply Equation.wiring
  intro l c out
  cases h : (l.src i b).kind <;> simp [fill,bit,h]
lemma first (h : i.val = 0) : Equation input f g (fun z => bit (z (.src i b .back))) := by
  apply Equation.wiring
  intro l c out
  simp [fill,bit,first_gate l i h b]
lemma input_one [Fintype N] : Equation input f g (fun z =>
    (∑ j : N, bit (z (.ix i b j))) - 1) := by
  apply Equation.wiring
  intro l c out
  simp [fill,bit]
lemma prior_one (h : i.val ≠ 0) : Equation input f g (fun z =>
    (∑ j ∈ univ.filter (fun j : Fin g => j < i), bit (z (.prev i b j))) - 1) := by
  apply Equation.wiring
  intro l c out
  rw [sum_eq_single (l.src i b).prev]
  · simp [fill,bit,(l.src i b).earlier h]
  · intro j _ ne; simp [fill,bit,Ne.symm ne]
  · simp [(l.src i b).earlier h]
lemma input_excl (j k : N) (h : j ≠ k) : Equation input f g (fun z =>
    bit (z (.ix i b j)) * bit (z (.ix i b k))) := by
  apply Equation.wiring
  intro l c out
  by_cases a : (l.src i b).ix = j
  · simp [fill,bit,a,h]
  · simp [fill,bit,a]
lemma prior_excl (j k : Fin g) (h : j ≠ k) : Equation input f g (fun z =>
    bit (z (.prev i b j)) * bit (z (.prev i b k))) := by
  apply Equation.wiring
  intro l c out
  by_cases a : (l.src i b).prev = j
  · simp [fill,bit,a,h]
  · simp [fill,bit,a]
lemma literal_link (x : X) : Equation input f g (fun z =>
    bit (z (.src i b .fixed)) * (bit (z (.port i b x)) - bit (z (.literal i b)))) := by
  apply Equation.wiring
  intro l c out
  cases h : (l.src i b).kind <;> simp [fill,bit,h]
lemma input_link (j : N) (x : X) : Equation input f g (fun z =>
    bit (z (.src i b .input)) * bit (z (.ix i b j)) *
      (bit (z (.port i b x)) - bit (input x j))) := by
  apply Equation.wiring
  intro l c out
  by_cases h : (l.src i b).ix = j
  · cases a : (l.src i b).kind <;> simp [fill,bit,a,h]
  · simp [fill,bit,h]
lemma prior_link (j : Fin g) (x : X) : Equation input f g (fun z =>
    bit (z (.src i b .back)) * bit (z (.prev i b j)) *
      (bit (z (.port i b x)) - bit (z (.output j x)))) := by
  apply Equation.wiring
  intro l c out
  by_cases h : (l.src i b).prev = j
  · cases a : (l.src i b).kind <;> simp [fill,bit,a,h]
  · simp [fill,bit,h]
end Equation
end Pub49
