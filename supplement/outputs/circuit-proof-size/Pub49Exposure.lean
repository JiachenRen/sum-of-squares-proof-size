import Pub49SOS
import Pub49Chance
open Finset
open scoped symmDiff
noncomputable section
namespace Pub49
set_option linter.unusedSectionVars false
variable {I X : Type} [DecidableEq I] [DecidableEq X]

variable {V S T : Type} [Fintype I] [Fintype X] [Fintype S] [Nonempty S]
  [Fintype T] [Nonempty T] [DecidableEq V]
abbrev Freeze (I : Type) := I → Fin 128
def clamp (f : Freeze I) (y : Cube I) : Cube I := fun i =>
  if f i = 0 then false else if f i = 1 then true else y i
def live (f : Freeze I) (A : Finset I) : Finset I := A.filter fun i => 1 < (f i).val
lemma blocked (f : Freeze I) (y : Cube I) (i : I) (b : Bool) (e : clamp f y i = b) :
    f i ≠ if b then 0 else 1 := by
  intro a
  cases b <;> simp_all [clamp]

abbrev Signal (S I : Type) := S → Cube I → Bool
/-- Point positions include all the lookup intermediates. Row positions must
    have a seed-independent row and may charge the *entire* row. -/
inductive Exposed (R : S → X → Finset I) (z : S → X → T) (e : Signal S I) : Prop
 | point (h : ∀ s, (∀ y y', e s y = e s y') ∨ ∃ i, ∀ y, e s y = y i)
 | row (x : X) (loc : ∀ s y y', (∀ i ∈ R s x, y i = y' i) → e s y = e s y')
     (test : Bool → T → Prop) (cost : ∀ b, prob (test b) ≤ 7/8)
     (ok : ∀ s y, test (e s y) (z s x))

variable {R : S → X → Finset I} {z : S → X → T}
  {valn : S → Cube I → Cube V} {L r d : ℕ}
structure Cover (R : S → X → Finset I) (z : S → X → T)
    (valn : S → Cube I → Cube V) (m : Mon V) where
  wide : Finset X
  narrow : S → Finset I
  test : X → T → Prop
  bad : S → I → Fin 128
  cost : ∀ x ∈ wide, prob (test x) ≤ 7/8
  need : ∀ s y, val m (valn s y) ≠ 0 → ∀ x ∈ wide, test x (z s x)
  slot : ∀ s f y, val m (valn s (clamp f y)) ≠ 0 → ∀ i ∈ narrow s, f i ≠ bad s i
  localize : ∀ s, Uses (wide.biUnion (R s) ∪ narrow s) (pull (valn s) (val m))

lemma liveLit {m : Mon V} {a : Cube V} {l : V × Bool} (hl : l ∈ m)
    (h : val m a ≠ 0) : a l.1 = l.2 := by
  by_contra n
  exact h (prod_eq_zero hl (by simp [lit,n]))

/-- No disjointness needed. On each row or slot, one selected literal is enough. -/
lemma cover_exists (exp : ∀ v, Exposed R z (fun s y => valn s y v)) (m : Mon V) :
    Nonempty (Cover R z valn m) := by
  classical
  let row (x : X) (p : T → Prop) := prob p ≤ 7/8 ∧
    (∀ s y, val m (valn s y) ≠ 0 → p (z s x))
  let slot (s : S) (i : I) (b : Fin 128) := ∀ f y,
    val m (valn s (clamp f y)) ≠ 0 → f i ≠ b
  let A := univ.filter fun x => ∃ p, row x p
  let B (s : S) := univ.filter fun i => ∃ b, slot s i b
  have gr (x : X) : ∃ p, x ∈ A → row x p := by
    by_cases e : x ∈ A
    · obtain ⟨p,hp⟩ := (mem_filter.mp e).2
      exact ⟨p,fun _ => hp⟩
    · exact ⟨fun _ => True, by simp [e]⟩
  have gs (s : S) (i : I) : ∃ b, i ∈ B s → slot s i b := by
    by_cases e : i ∈ B s
    · obtain ⟨b,hb⟩ := (mem_filter.mp e).2
      exact ⟨b,fun _ => hb⟩
    · exact ⟨0, by simp [e]⟩
  choose test ht using gr
  choose bad hb using gs
  refine ⟨⟨A,B,test,bad,fun x hx => (ht x hx).1,fun s y h x hx => (ht x hx).2 s y h,
    fun s f y h i hi => hb s i hi f y h, ?_⟩⟩
  intro s y y' same
  apply prod_congr rfl
  intro l hl
  apply congrArg (lit l)
  cases exp l.1 with
  | point h =>
    rcases h s with u | ⟨i,hi⟩
    · exact u _ _
    · rw [hi,hi]
      apply same
      refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, if l.2 then 0 else 1, ?_⟩)
      intro f a e
      exact blocked f a i _ ((hi _).symm.trans (liveLit hl e))
  | row x loc p hp ok =>
    have a : x ∈ A := by
      refine mem_filter.mpr ⟨mem_univ _, p l.2, hp _, ?_⟩
      intro t b e
      rw [← liveLit hl e]
      exact ok _ _
    exact loc _ _ _ (fun i hi => same _ (mem_union_left _ (mem_biUnion.mpr ⟨x,a,hi⟩)))

def sub (valn : S → Cube I → Cube V) (w : S × Freeze I) (y : Cube I) : Cube V :=
  valn w.1 (clamp w.2 y)

lemma Cover.degree {m : Mon V} (c : Cover R z valn m) (s : S) (f : Freeze I)
    (width : ∀ x, (R s x).card ≤ d) (a : c.wide.card < L)
    (b : (c.narrow s).card < 8*L) :
    Reduced (sub valn (s,f)) (L*d+8*L) m := by
  refine ⟨c.wide.biUnion (R s) ∪ c.narrow s,?_,?_⟩
  case refine_2 =>
    exact show Uses (c.wide.biUnion (R s) ∪ c.narrow s) (pull (sub valn (s,f)) (val m)) from by
      intro y y' e
      apply c.localize s
      intro i hi
      simp [clamp,e i hi]
  have t : (c.wide.biUnion (R s)).card ≤ L*d := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (s := c.wide) (g := fun _ => d) fun x _ => width x).trans
    simpa using Nat.mul_le_mul_right d a.le
  exact (card_union_le _ _).trans (Nat.add_le_add t b.le)

lemma restriction_bound (exp : ∀ v, Exposed R z (fun s y => valn s y v))
    (ind : IndependentTo r z) (lh : L ≤ r) (width : ∀ s x, (R s x).card ≤ d)
    (m : Mon V) :
    prob (fun w => ¬Reduced (sub valn w) (L*d+8*L) m) ≤
      (7/8)^L + (127/128)^(8*L) := by
  obtain ⟨c⟩ := cover_exists exp m
  let A (s : S) := L ≤ c.wide.card ∧ ∃ y, val m (valn s y) ≠ 0
  let B (w : S × Freeze I) := 8*L ≤ (c.narrow w.1).card ∧
    ∃ y, val m (sub valn w y) ≠ 0
  have ha : prob A ≤ (7/8)^L := by
    by_cases h : L ≤ c.wide.card
    · apply ind.bound h lh c.test (by norm_num) c.cost
      rintro s ⟨_,y,e⟩; exact c.need s y e
    · rw [prob_empty (fun _ a => h a.1)]
      positivity
  have hb : prob B ≤ (127/128)^(8*L) := by
    rw [prob_prod]
    apply mean_bound
    intro s
    by_cases h : 8*L ≤ (c.narrow s).card
    · apply (uniform_independent (T := Fin 128) (I := I) (8*L)).bound h le_rfl
        (fun i b => b ≠ c.bad s i) (by norm_num)
      · intro i _
        change prob (fun b => ¬ b = c.bad s i) ≤ _
        rw [prob_not,prob_eq,Fintype.card_fin]; norm_num
      · rintro f ⟨_,y,e⟩
        exact c.slot s f y e
    · rw [prob_empty (fun _ a => h a.1)]
      positivity
  refine (prob_pair (Q := fun w : S × Freeze I => A w.1) (W := B) ?_).trans
    (add_le_add ((prob_fst A).le.trans ha) hb)
  rintro ⟨s,f⟩ e
  by_cases t : ∃ y, val m (sub valn (s,f) y) ≠ 0
  · by_cases a : L ≤ c.wide.card
    · obtain ⟨y,u⟩ := t
      exact Or.inl ⟨a,clamp f y,u⟩
    by_cases b : 8*L ≤ (c.narrow s).card
    · exact Or.inr ⟨b,t⟩
    exact (e (c.degree s f (width s) (by omega) (by omega))).elim
  · push_neg at t
    exact (e ⟨∅,by simp,fun y y' _ => (t y).trans (t y').symm⟩).elim

end Pub49
