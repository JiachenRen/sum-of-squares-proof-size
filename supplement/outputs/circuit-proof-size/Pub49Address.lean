import Pub49Freeze
open Finset
open scoped symmDiff
noncomputable section
namespace Pub49
set_option linter.unusedSectionVars false
variable {I X : Type} [DecidableEq I] [DecidableEq X]

variable {K B S : Type} [DecidableEq K] [DecidableEq B] [Fintype K] [Fintype B] [Nonempty B]
  [Fintype S] [Nonempty S]
abbrev Addr (X K B : Type) := X × K → B
def addr (a : Addr X K B) (x : X) : Finset (K × B) :=
  univ.image (fun j => (j,a (x,j)))
@[simp] lemma mem_addr (a : Addr X K B) (x : X) (j : K) (b : B) :
    (j,b) ∈ addr a x ↔ a (x,j) = b := by simp [addr]
lemma addr_card (a : Addr X K B) (x : X) : (addr a x).card ≤ Fintype.card K :=
  card_image_le.trans (by simp)

def scatter (a : Addr X K B) (P : Finset (X × K)) : Finset (K × B) :=
  rows (fun p => {(p.2, a p)}) P

lemma scatter_all (a : Addr X K B) (J : Finset X) :
    scatter a (J ×ˢ univ) = rows (addr a) J := by
  ext ⟨k,b⟩
  simp only [scatter,rows,mem_filter,mem_univ,true_and,prod_product,mem_addr,mem_singleton,
    Prod.mk.injEq]
  have e (x : X) : ∏ j : K, pm (decide (k = j ∧ b = a (x,j))) =
      pm (decide (a (x,k) = b)) := by
    rw [prod_eq_single k]
    · simp [eq_comm]
    · intro j _ h
      simp [Ne.symm h,pm]
    · simp
  simp_rw [e]

lemma scatter_add (a : Addr X K B) (P : Finset (X × K)) (p : X × K) (h : p ∉ P) :
    scatter a (insert p P) = scatter a P ∆ {(p.2,a p)} := by
  have e : insert p P = P ∆ {p} := by
    ext q; by_cases hx : q = p <;> simp [symmDiff_def,hx,h]
  unfold scatter
  rw [e,rows_xor,rows_singleton]

lemma scatter_congr {a b : Addr X K B} {P : Finset (X × K)}
    (h : ∀ i ∈ P, a i = b i) : scatter a P = scatter b P := by
  ext j
  simp only [scatter,rows,mem_filter]
  have e : ∏ p ∈ P, pm (decide (j ∈ ({(p.2,a p)} : Finset (K × B)))) =
      ∏ p ∈ P, pm (decide (j ∈ ({(p.2,b p)} : Finset (K × B)))) := by
    apply prod_congr rfl; intro p hp; simp [h p hp]
  rw [e]

lemma scatter_slots (a : Addr X K B) (J : Finset X) (P : Finset (X × K))
    (subP : P ⊆ J ×ˢ univ) (k : K) :
    (univ.filter (fun b => (k,b) ∈ scatter a P)).card ≤ J.card := by
  apply le_trans _ (card_image_le (s := J) (f := fun x => a (x,k)))
  apply card_le_card
  intro b hb
  have e := (mem_filter.mp (mem_filter.mp hb).2).2
  by_contra n
  have e' : ∏ p ∈ P, pm (decide ((k,b) ∈ ({(p.2,a p)} : Finset (K × B)))) = 1 := by
    apply prod_eq_one
    rintro ⟨x,j⟩ hx
    have m := (mem_product.mp (subP hx)).1
    have f : a (x,k) ≠ b := fun t => n (mem_image.mpr ⟨x,m,t⟩)
    by_cases q : k = j
    · subst j; simp [Ne.symm f,pm]
    · simp [q,pm]
  rw [e'] at e
  norm_num at e

/-- A test on at most r rows is unchanged in expectation by resampling
    one of their address coordinates. This is the only hash law used here. -/
def AddressLaw (r : ℕ) (a : S → Addr X K B) :=
  ∀ J : Finset X, J.card ≤ r → ∀ p ∈ J ×ˢ (univ : Finset K),
    ∀ g : Addr X K B → ℝ, (∀ u v, (∀ q ∈ J ×ˢ (univ : Finset K), u q = v q) → g u = g v) →
      mean (fun s => g (a s)) = mean fun s => mean fun b => g (Function.update (a s) p b)

lemma AddressLaw.estimate {r : ℕ} {a : S → Addr X K B} (h : AddressLaw r a)
    (room : 64*r ≤ Fintype.card B) (J : Finset X) (small : J.card ≤ r)
    (P : Finset (X × K)) (subP : P ⊆ J ×ˢ univ) :
    mean (fun s => potential (scatter (a s) P)) ≤ (1/4 : ℝ)^P.card := by
  induction P using Finset.induction_on with
  | empty => simp [scatter,potential,mean_const]
  | @insert p P hp ih =>
    have inc : P ⊆ J ×ˢ (univ : Finset K) := Subset.trans (subset_insert _ _) subP
    have g := h J small p (subP (mem_insert_self _ _))
      (fun u => potential (scatter u (insert p P))) (fun u v e =>
        congrArg potential (scatter_congr fun i hi => e i (subP hi)))
    rw [g,card_insert_of_not_mem hp,pow_succ,mul_comm _ (1/4 : ℝ)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih inc) (by norm_num : (0 : ℝ) ≤ 1/4))
    rw [← mean_mul]
    apply mean_mono
    intro s
    have e (b : B) : scatter (Function.update (a s) p b) (insert p P) =
        scatter (a s) P ∆ {(p.2,b)} := by
      rw [scatter_add _ _ _ hp, Function.update_same]
      congr 1
      apply scatter_congr
      exact fun i hi => Function.update_noteq (by rintro rfl; contradiction) _ _
    dsimp only
    simp_rw [e]
    rw [mul_comm]
    apply scatter_step (fun b => (p.2,b))
    have w := scatter_slots (a s) J P inc p.2
    omega

lemma AddressLaw.fixed {r : ℕ} {a : S → Addr X K B} (h : AddressLaw r a)
    (room : 64*r ≤ Fintype.card B) (J : Finset X) (small : J.card ≤ r) :
    prob (fun w : S × Freeze (K × B) =>
      2 * (rows (fun x => live w.2 (addr (a w.1) x)) J).card < Fintype.card K * J.card) ≤
      (3/4)^(Fintype.card K * J.card) := by
  simp_rw [rows_live]
  refine shortage _ (fun s => rows (addr (a s)) J) ?_
  have e := h.estimate room J small (J ×ˢ univ) (Subset.refl _)
  simpa [scatter_all,card_product,mul_comm] using e
end Pub49
