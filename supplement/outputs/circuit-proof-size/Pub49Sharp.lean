import Pub49Cost
open Finset
noncomputable section
namespace Pub49.Fast

/-- The previously assumed generator, with only a binary multiplication
    hypothesis. Its absolute constant is independent of all row sets. -/
theorem hash_circuits {k : ℕ} (fast : FastProduct k) : HashCircuits (factor k) := by
  intro n r hn hr J
  have pos : 0 < r := by omega
  obtain ⟨lo,hi⟩ := addresses pos
  obtain ⟨a,z,G,budget,law,ind⟩ := sampler fast pos hn (field_fit n r) J
  exact ⟨_,_,lo,hi,a,z,G,budget.trans (fast_expense k hn pos),law,ind⟩

/-- Theorem 1 for rounded logarithms. -/
theorem sharp {k : ℕ} (fast : FastProduct k) (n r g : ℕ)
    (hn : 1 ≤ n) (hr : 65536 ≤ r) (size : (factor k+17000)*cost n r ≤ g)
    (J : Finset (Input n)) (f : Input n → Bool) :
    Hard (readRow J) (fun x => f x.val) g r := by
  exact @theorem_one _ (hash_circuits fast) n r g hn hr size J f

/-- An unconditional bound, paying the quadratic elementary multiplication
    cost. There is no external circuit or generator hypothesis. -/
theorem unconditional (n r g : ℕ)
    (hn : 1 ≤ n) (hr : 65536 ≤ r) (size : 16000000*r*(base n r)^2 ≤ g)
    (J : Finset (Input n)) (f : Input n → Bool) :
    Hard (readRow J) (fun x => f x.val) g r := by
  have pos : 0 < r := by omega
  obtain ⟨lo,hi⟩ := addresses pos
  obtain ⟨a,z,G,budget,law,ind⟩ := sampler elementary pos hn (field_fit n r) J
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hm : 0 < 2^widthBits r := by omega
  letI : Nonempty (Fin (2^widthBits r)) := ⟨⟨0,hm⟩⟩
  have hx : Fintype.card (Row J) ≤ 2^n := by
    have le := Fintype.card_le_of_injective (fun x : Row J => x.val) Subtype.val_injective
    simpa [Input,Cube,Fintype.card_fun] using le
  have paid : G.cost + 8500*(n+1)*r ≤ g :=
    (Nat.add_le_add_right budget _).trans ((elementary_expense hn pos).trans size)
  have t : Hard (readRow J) (fun x => f x.val) g r :=
    all_tables_linear (readRow J) a z G (law hm) ind hx (Fintype.card_fin _)
      (by simpa using lo) (by simpa using hi) hr paid (fun x => f x.val)
  exact @t
end Pub49.Fast
