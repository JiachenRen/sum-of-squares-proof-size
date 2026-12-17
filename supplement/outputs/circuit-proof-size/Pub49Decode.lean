import Pub49Prog
open Finset
noncomputable section
namespace Pub49.Fast
variable {N X S : Type} {input : X → N → Bool}
variable {A : Prog input S} {w : ℕ}

lemma both {f : S → X → Bool} (h : A.Has f) :
    ∃ Z, Grows A Z 1 ∧ ∀ e : Bool, Z.Has (fun s x => decide (f s x = e)) := by
  obtain ⟨Z,g,hz⟩ := negate h
  refine ⟨Z,g,?_⟩
  intro e; cases e
  · convert hz using 1; funext s x; cases f s x <;> rfl
  · convert g.keep h using 1; funext s x; cases f s x <;> rfl

def rest (a : Input (w+1)) : Input w := fun i => a i.succ
lemma word_eq (a b : Input (w+1)) :
    decide (a = b) = Op.conj.eval (decide (a 0 = b 0)) (decide (rest a = rest b)) := by
  have e : a = b ↔ a 0 = b 0 ∧ rest a = rest b := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h,k⟩; funext i
      exact Fin.cases h (fun j => congrFun k j) i
  simp [e,Op.eval]

/-- Share the shorter decoder across all outputs. -/
theorem decode (f : S → X → Input w) (h : ∀ i, A.Has (fun s x => f s x i)) :
    ∃ Z, Grows A Z (3*(2^w-1)) ∧ ∀ v : Input w, Z.Has (fun s x => decide (f s x = v)) := by
  induction w with
  | zero =>
    refine ⟨A,by simpa using idle A,?_⟩
    intro v
    have e (s x) : f s x = v := by funext i; exact Fin.elim0 i
    simp only [e]; exact .bit (fun _ => true)
  | succ w ih =>
    obtain ⟨B,ab,tail⟩ := ih (fun s x => rest (f s x)) (fun i => h i.succ)
    obtain ⟨C,bc,head⟩ := both (ab.keep (h 0))
    let P := fun (Z : Prog input S) (v : Input (w+1)) => Z.Has (fun s x => decide (f s x = v))
    have mono : ∀ {B Z : Prog input S} {c}, Grows B Z c → ∀ v, P B v → P Z v :=
      fun g _ hv => g.keep hv
    obtain ⟨Z,cz,hz⟩ := assemble (A:=C) (b:=1) univ P mono (by
      intro D keep v _
      obtain ⟨Y,g,out⟩ := append .conj (keep (head (v 0))) (keep (bc.keep (tail (rest v))))
      refine ⟨Y,g,?_⟩
      change Y.Has (fun s x => decide (f s x = v))
      simp only [word_eq]; exact out)
    refine ⟨Z,((ab.plus bc).plus cz).up ?_, fun v => hz v (mem_univ _)⟩
    have hpow : 0 < 2^w := pow_pos (by decide) w
    simp only [card_univ,Input,Cube,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
      mul_one,pow_succ]; omega

variable {K : Type} [Fintype K] {m : ℕ}

lemma decode_all (code : Input w ≃ Fin m) (f : S → X → K → Input w)
    (h : ∀ j i, A.Has (fun s x => f s x j i)) :
    ∃ Z, Grows A Z (Fintype.card K * (3*(2^w-1))) ∧
      ∀ j b, Z.Has (fun s x => decide (code (f s x j) = b)) := by
  let P := fun (Z : Prog input S) (j : K) =>
    ∀ b, Z.Has (fun s x => decide (code (f s x j) = b))
  have mono : ∀ {B Z : Prog input S} {c}, Grows B Z c → ∀ j, P B j → P Z j :=
    fun g _ hv i => g.keep (hv i)
  obtain ⟨Z,g,hz⟩ := assemble (A:=A) (b:=3*(2^w-1)) univ P mono (by
    intro B keep j _
    obtain ⟨Y,g,out⟩ := decode (fun s x => f s x j) (A:=B) (fun i => keep (h j i))
    refine ⟨Y,g,?_⟩
    intro b
    convert out (code.symm b) using 1
    funext s x; simp [Equiv.eq_symm_apply])
  exact ⟨Z,by simpa using g,fun j => hz j (mem_univ _)⟩
end Pub49.Fast
