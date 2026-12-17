import Pub49Address
import Pub49Budget
open Finset
open scoped symmDiff
noncomputable section
namespace Pub49
set_option linter.unusedSectionVars false
variable {I X : Type} [DecidableEq I] [DecidableEq X]


lemma ch_clamp (A : Finset I) (f : Freeze I) (y : Cube I) :
    ch A (clamp f y) = ch A (clamp f (fun _ => false)) * ch (live f A) y := by
  unfold ch live
  rw [prod_filter, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : 1 < (f i).val
  · have a : f i ≠ 0 := by omega
    have b : f i ≠ 1 := by omega
    simp [clamp,a,b,h,pm]
  · have a : f i = 0 ∨ f i = 1 := by omega
    rcases a with a|a <;> simp [clamp,a]

def fixedSign (A : Finset I) (f : Freeze I) : Bool :=
  decide (ch A (clamp f (fun _ => false)) = -1)
lemma fixedSign_eq (A : Finset I) (f : Freeze I) :
    pm (fixedSign A f) = ch A (clamp f (fun _ => false)) := by
  have e : ch A (clamp f (fun _ => false)) * ch A (clamp f (fun _ => false)) = 1 :=
    squareProd (a := fun i => pm (clamp f (fun _ => false) i)) (fun _ => pm_mul _)
  let t := ch A (clamp f (fun _ => false))
  have h : (t-1)*(t+1) = 0 := by change t * t = 1 at e; linarith
  change pm (decide (t = -1)) = t
  rcases mul_eq_zero.mp h with b|b
  · have a : t = 1 := by linarith
    norm_num [a,pm]
  · have a : t = -1 := by linarith
    norm_num [a,pm]

lemma ErrorForm.freeze {R : X → Finset I} {sig : X → Bool} {g : Fn I}
    (h : ErrorForm R sig g) (f : Freeze I) :
    ErrorForm (fun x => live f (R x)) (fun x => xor (fixedSign (R x) f) (sig x))
      (fun y => g (clamp f y)) := by
  rcases h with e | ⟨x,c,e⟩
  · left; rw [e]; rfl
  right
  refine ⟨x,c * pm (fixedSign (R x) f),fun y => ?_⟩
  dsimp only
  rw [e,ch_clamp,← fixedSign_eq,pm_xor]
  have a := pm_mul (fixedSign (R x) f)
  have q := congrArg (fun t => c * pm (sig x) * t) a
  dsimp only at q
  linarith

variable {K B S T V P Q : Type} [Fintype X] [DecidableEq K] [DecidableEq B]
  [Fintype K] [Fintype B] [Nonempty B] [Fintype S] [Nonempty S]
  [Fintype T] [Nonempty T] [DecidableEq V] [Fintype P] [Fintype Q]
  {n r : ℕ} {a : S → Addr X K B}

lemma globalExpansion (h : AddressLaw r a) (hx : Fintype.card X ≤ 2^n)
    (hd : Fintype.card K = 16*(n+1)) (room : 64*r ≤ Fintype.card B) :
    prob (fun w : S × Freeze (K × B) =>
      ¬ Expansion (fun x => live w.2 (addr (a w.1) x)) r (Fintype.card K)) ≤ 1/8 := by
  apply le_trans _ (count_union hx hd _ (h.fixed room))
  apply prob_mono
  intro w hn
  by_contra! no
  apply hn
  refine ⟨by omega,fun x => (card_filter_le _ _).trans (addr_card _ _),?_⟩
  intro J hj
  by_cases h0 : 0 < J.card
  · exact no J h0 hj
  · rw [show J.card = 0 by omega, mul_zero]; exact Nat.zero_le _

/-- The simultaneous restriction. There is no dependence on the number of
    possible wires or on the lengths of the literal products. -/
theorem simultaneous {z : S → X → T} {v : S → Cube (K × B) → Cube V}
    (h : AddressLaw r a) (hz : IndependentTo r z)
    (hx : Fintype.card X ≤ 2^n) (hd : Fintype.card K = 16*(n+1))
    (room : 64*r ≤ Fintype.card B) (hr : 65536 ≤ r)
    (ex : ∀ w, Exposed (fun s => addr (a s)) z (fun s y => v s y w))
    (M : Finset (Mon V)) (small : M.card^32 ≤ 2^(r/1024)) :
    ∃ (s : S) (f : Freeze (K × B)),
      Expansion (fun x => live f (addr (a s) x)) r (Fintype.card K) ∧
      ∀ m ∈ M, Reduced (sub v (s,f)) (r/1024 * Fintype.card K + 8*(r/1024)) m := by
  let L := r/1024
  let D := L * Fintype.card K + 8*L
  let G (w : S × Freeze (K × B)) :=
    Expansion (fun x => live w.2 (addr (a w.1) x)) r (Fintype.card K)
  let E (m : Mon V) (w : S × Freeze (K × B)) := ¬ Reduced (sub v w) D m
  have u : prob (fun w => ∃ m ∈ M, E m w) ≤
      M.card * ((7/8)^L + (127/128)^(8*L)) := by
    refine (prob_union M E (fun _ e => e)).trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro m _
    exact restriction_bound ex hz (show L ≤ r by dsimp [L]; omega)
      (fun s x => addr_card _ _) m
  have fail : prob (fun w => ¬G w ∨ ∃ m ∈ M, E m w) < 1 :=
    lt_of_le_of_lt ((prob_pair (Q := fun w => ¬G w) (W := fun w => ∃ m ∈ M, E m w)
      (fun _ e => e)).trans (add_le_add (globalExpansion h hx hd room) u))
        (slack (by omega) small)
  obtain ⟨⟨s,f⟩,ok⟩ := escape fail
  exact ⟨s,f,Classical.byContradiction fun b => ok (Or.inl b),
    fun m hm => Classical.byContradiction fun b => ok (Or.inr ⟨m,hm,b⟩)⟩

/-- Exact integer version. Size to the power 32 exceeds 2^floor(r/1024).
    All hypotheses concern the random seed and individual tableau positions
    before any proof or family of monomials is selected. -/
theorem size_bound {z : S → X → T} {v : S → Cube (K × B) → Cube V}
    (h : AddressLaw r a) (hz : IndependentTo r z)
    (hx : Fintype.card X ≤ 2^n) (hd : Fintype.card K = 16*(n+1))
    (room : 64*r ≤ Fintype.card B) (hr : 65536 ≤ r)
    (ex : ∀ w, Exposed (fun s => addr (a s)) z (fun s y => v s y w))
    (sig : X → Bool) (eqs : P → Fn V)
    (err : ∀ s i, ErrorForm (addr (a s)) sig (pull (v s) (eqs i)))
    (p : Refutation eqs Q) : 2^(r/1024) < p.size^32 := by
  by_contra! small
  obtain ⟨s,f,g,red⟩ := simultaneous h hz hx hd room hr ex p.support
    ((Nat.pow_le_pow_left p.distinct_le_size 32).trans small)
  have hs : 64 ≤ r/1024 := by omega
  have a1 : r/1024 * 1024 ≤ r := by omega
  have a2 : 16 ≤ Fintype.card K := by omega
  refine p.obstruction (fun x => xor (fixedSign (addr (a s) x) f) (sig x))
    g ?_ ?_ (by omega) (sub v (s,f)) (fun i => (err s i).freeze f) red
  · nlinarith [Nat.mul_le_mul_right (Fintype.card K) a1,Nat.mul_le_mul_left (r/1024) a2]
  · nlinarith
end Pub49
