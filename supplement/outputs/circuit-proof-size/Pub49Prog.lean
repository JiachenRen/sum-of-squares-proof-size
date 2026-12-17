import Pub49Theorem
open Finset
noncomputable section
namespace Pub49.Fast
variable {N X S : Type} {input : X → N → Bool}

/-- A prefix of a Boolean circuit, with the same source grammar as Generator. -/
structure Prog (input : X → N → Bool) (S : Type) where
  len : ℕ
  d : ℕ → S → X → Bool
  step : ∀ i < len, ∃ o : Op, ∃ u v, Raw input d i u ∧ Raw input d i v ∧
    ∀ s x, d i s x = o.eval (u s x) (v s x)

def Prog.empty (input : X → N → Bool) (S : Type) : Prog input S :=
  ⟨0,fun _ _ _ => false, by intro i hi; omega⟩
lemma Prog.empty_len (input : X → N → Bool) (S : Type) :
    (Prog.empty input S).len = 0 := rfl
abbrev Prog.Has (A : Prog input S) := Raw input A.d A.len
structure Grows (A Z : Prog input S) (b : ℕ) : Prop where
  bound : Z.len ≤ A.len + b
  keep : ∀ {u}, A.Has u → Z.Has u

variable {A B Z : Prog input S} {b c : ℕ} {u v : S → X → Bool}
lemma idle (A : Prog input S) : Grows A A 0 := ⟨le_rfl,fun h => h⟩
lemma Grows.plus (h : Grows A B b) (g : Grows B Z c) : Grows A Z (b+c) :=
  ⟨by have := h.bound; have := g.bound; omega, fun w => g.keep (h.keep w)⟩
lemma Grows.up (h : Grows A Z b) (le : b ≤ c) : Grows A Z c :=
  ⟨h.bound.trans (Nat.add_le_add_left le _), h.keep⟩

lemma rawExtend {D D' : ℕ → S → X → Bool} {i j : ℕ} (a : Raw input D i u)
    (le : i ≤ j) (same : ∀ l < i, D' l = D l) : Raw input D' j u := by
  cases a with
  | bit f => exact .bit f
  | var k => exact .var k
  | back k h => rw [← same k h]; exact .back k (h.trans_le le)

lemma append (o : Op) (hu : A.Has u) (hv : A.Has v) :
    ∃ Z, Grows A Z 1 ∧ Z.Has (fun s x => o.eval (u s x) (v s x)) := by
  let D := Function.update A.d A.len (fun s x => o.eval (u s x) (v s x))
  have same (i) (hi : i < A.len) : D i = A.d i := Function.update_noteq hi.ne _ _
  have last : D A.len = (fun s x => o.eval (u s x) (v s x)) := Function.update_same _ _ _
  let Z : Prog input S := ⟨A.len+1,D,by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
    · obtain ⟨p,a,b,ha,hb,hp⟩ := A.step i lt
      refine ⟨p,a,b,rawExtend ha le_rfl (fun j h => same j (h.trans lt)),
        rawExtend hb le_rfl (fun j h => same j (h.trans lt)),?_⟩
      rw [same i lt]; exact hp
    · subst i
      refine ⟨o,u,v,rawExtend hu le_rfl same,rawExtend hv le_rfl same,?_⟩
      rw [last]; exact fun _ _ => rfl⟩
  refine ⟨Z,⟨le_rfl,fun w => rawExtend w (Nat.le_succ _) same⟩,?_⟩
  rw [← last]
  exact .back _ (Nat.lt_succ_self _)

lemma negate (hu : A.Has u) : ∃ Z, Grows A Z 1 ∧ Z.Has (fun s x => !(u s x)) :=
  append .neg hu hu

lemma exclusive (hu : A.Has u) (hv : A.Has v) :
    ∃ Z, Grows A Z 4 ∧ Z.Has (fun s x => xor (u s x) (v s x)) := by
  obtain ⟨B,ab,uv⟩ := append .conj hu hv
  obtain ⟨C,bc,nuv⟩ := negate uv
  obtain ⟨D,cd,dis⟩ := append .disj (bc.keep (ab.keep hu)) (bc.keep (ab.keep hv))
  obtain ⟨Z,dz,out⟩ := append .conj dis (cd.keep nuv)
  refine ⟨Z,((ab.plus bc).plus cd).plus dz,?_⟩
  convert out using 1
  funext s x
  cases u s x <;> cases v s x <;> rfl

/-- Repeat a construction on each index, retaining all previous outputs. -/
lemma assemble {I : Type} (T : Finset I) (P : Prog input S → I → Prop)
    (mono : ∀ {B Z : Prog input S} {c}, Grows B Z c → ∀ i, P B i → P Z i)
    (build : ∀ B, (∀ {v}, A.Has v → B.Has v) → ∀ i ∈ T, ∃ Z, Grows B Z b ∧ P Z i) :
    ∃ Z, Grows A Z (T.card*b) ∧ ∀ i ∈ T, P Z i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨A,by simpa using idle A,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨B,ab,hb⟩ := ih (fun C h j hj => build C h j (mem_insert_of_mem hj))
    obtain ⟨Z,bz,hz⟩ := build B ab.keep i (mem_insert_self _ _)
    refine ⟨Z,by rw [card_insert_of_not_mem hi,add_mul,one_mul]; exact ab.plus bz,?_⟩
    intro j hj
    rcases mem_insert.mp hj with e|hj
    · subst j; exact hz
    · exact mono bz j (hb j hj)

lemma embed {Y M : Type} {src : Y → M → Bool} (D : Prog src Unit)
    (A : Prog input S) (arg : S → X → Y)
    (h : ∀ j, A.Has (fun s x => src (arg s x) j)) (i : ℕ) (hi : i ≤ D.len) :
    ∃ Z, Grows A Z i ∧ ∀ {w}, Raw src D.d i w → Z.Has (fun s x => w () (arg s x)) := by
  induction i with
  | zero =>
    refine ⟨A,idle A,?_⟩
    intro w hw
    cases hw with
    | bit f => exact .bit (fun _ => f ())
    | var j => exact h j
    | back j lt => omega
  | succ i ih =>
    obtain ⟨B,ab,hb⟩ := ih (by omega)
    obtain ⟨op,u,v,hu,hv,hstep⟩ := D.step i hi
    obtain ⟨Z,bz,out⟩ := append op (hb hu) (hb hv)
    refine ⟨Z,ab.plus bz,?_⟩
    intro w hw
    cases hw with
    | bit f => exact .bit (fun _ => f ())
    | var j => exact bz.keep (ab.keep (h j))
    | back j lt =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with hj|hj
      · exact bz.keep (hb (.back j hj))
      · subst j
        simp only [hstep]
        exact out
end Pub49.Fast
