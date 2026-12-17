import Pub49Common
open Finset
noncomputable section
namespace Pub49
variable {V : Type} {L : ℕ} {M : Finset (Mon V)} {eqs : Fn V → Prop}
  {F : Functional V}

lemma Space.one : Space M L 1 := by
  simpa only [val_empty,mul_one] using
    (Space.atom (M := M) (L := L) ∅ ∅ (Or.inr rfl) (by simp))

lemma Functional.sum (F : Functional V) {T : Type} (s : Finset T) (v : T → Fn V) :
    F.F (∑ i ∈ s, v i) = ∑ i ∈ s, F.F (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    have h := F.add 0 0
    rw [add_zero] at h
    linarith
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,F.add,ih]

lemma Witness.radical (h : Witness M L eqs F) {v : Fn V}
    (hv : Space M L v) (zero : F.F (v*v) = 0)
    (a : Fn V) (ha : Space M L a) : F.F (a*v) = 0 := by
  by_contra e
  let c := (-1-F.F (a*a))/(2*F.F (a*v))
  let b := fun y => c*v y
  have pos := h.1 _ (ha.sum (hv.scale c))
  have t : (a+b)*(a+b) = a*a + (fun y => (2*c)*(a*v) y) + (fun y => c^2*(v*v) y) := by
    funext y; simp only [b, Pi.mul_apply, Pi.add_apply]; ring
  change 0 ≤ F.F ((a+b)*(a+b)) at pos
  rw [t,F.add,F.add,F.scale,F.scale,zero] at pos
  have nz : 2 * F.F (a*v) ≠ 0 := mul_ne_zero (by norm_num) e
  have ce : c * (2 * F.F (a*v)) = -1-F.F (a*a) := div_mul_cancel₀ _ nz
  linarith

/-- Every step may depend on any number of earlier equations. The common
    space is fixed throughout. No bound on the number of rule applications. -/
inductive Derived (M : Finset (Mon V)) (L : ℕ) (eqs : Fn V → Prop) : Fn V → Prop
 | initial {p} : eqs p → Derived M L eqs p
 | infer {v m k} (a u : Fin m → Fn V) (b : Fin k → Fn V)
     (prev : ∀ i, Derived M L eqs (u i))
     (multipliers : ∀ i, Space M L (a i)) (roots : ∀ j, Space M L (b j))
     (allowed : Space M L v)
     (identity : v*v + (∑ j, b j*b j) = ∑ i, a i * u i) :
     Derived M L eqs v

lemma Witness.vanish (h : Witness M L eqs F) {v : Fn V} (der : Derived M L eqs v) :
    ∀ a, Space M L a → F.F (a*v) = 0 := by
  induction der with
  | initial hp => exact h.2 _ hp
  | @infer v m k a u b _ ha hb hv e ih =>
    apply h.radical hv
    have p := congrArg F.F e
    rw [F.add,F.sum,F.sum,sum_eq_zero (fun i _ => ih i (a i) (ha i))] at p
    have q : 0 ≤ ∑ i, F.F (b i * b i) := sum_nonneg (fun i _ => h.1 _ (hb i))
    linarith [h.1 _ hv]

theorem no_reuse (h : ∃ F, Witness M L eqs F) : ¬Derived M L eqs 1 := by
  rintro proof
  obtain ⟨F,w⟩ := h
  have t := w.vanish proof 1 Space.one
  rw [mul_one,F.one] at t
  exact one_ne_zero t
end Pub49
