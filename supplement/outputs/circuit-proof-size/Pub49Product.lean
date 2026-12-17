import Pub49Prog
import Pub49Binary
open Finset
noncomputable section
namespace Pub49.Fast
variable {N X S : Type} {input : X → N → Bool}

open Polynomial

def wordCost (t : ℕ) := t * (1 + Nat.log 2 (2*t)) * (1 + Nat.log 2 (1+Nat.log 2 (4*t)))

abbrev Operand (t : ℕ) := {p : Pol // p.natDegree < t}
abbrev Args (t : ℕ) := Operand t × Operand t
def ports {t : ℕ} (a : Args t) : Fin t ⊕ Fin t → Bool
  | .inl i => digit a.1.val i.val
  | .inr i => digit a.2.val i.val

/-- Ordinary binary polynomial
    convolution with two length-t inputs and 2t output coefficients.
    Unit gives the circuit no private randomness. -/
def Convolution (charge : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, 0 < t → ∃ D : Prog (@ports t) Unit,
    D.len ≤ charge t ∧
    ∀ i : Fin (2*t), D.Has (fun _ a => digit (a.1.val * a.2.val) i.val)

def FastProduct (k : ℕ) := Convolution (fun t => k * wordCost t)

abbrev Word (A : Prog input S) (t : ℕ) (p : S → X → Pol) :=
  ∀ i : Fin t, A.Has (fun s x => digit (p s x) i.val)
variable {t b : ℕ} {charge : ℕ → ℕ} {A Z : Prog input S} {p q : S → X → Pol}

lemma Word.keep (h : Word A t p) {c : ℕ} (g : Grows A Z c) : Word Z t p :=
  fun i => g.keep (h i)
lemma Word.pad (h : Word A b p) (hp : ∀ s x, (p s x).natDegree < b) :
    Word A t p := by
  intro i
  by_cases hi : i.val < b
  · exact h ⟨i,hi⟩
  · have e (s x) : digit (p s x) i.val = false := digit_zero ((hp s x).trans_le (not_lt.mp hi))
    simp only [e]; exact .bit (fun _ => false)

lemma multiply (fast : Convolution charge) (pos : 0 < t)
    (hp : ∀ s x, (p s x).natDegree < t) (hq : ∀ s x, (q s x).natDegree < t)
    (ap : Word A t p) (aq : Word A t q) :
    ∃ Z, Grows A Z (charge t) ∧ Word Z (2*t) (fun s x => p s x * q s x) := by
  obtain ⟨D,cost,out⟩ := fast t pos
  let arg : S → X → Args t := fun s x => (⟨p s x,hp s x⟩,⟨q s x,hq s x⟩)
  have access (j) : A.Has (fun s x => ports (arg s x) j) := by
    cases j with
    | inl i => exact ap i
    | inr i => exact aq i
  obtain ⟨Z,g,hz⟩ := embed D A arg access D.len le_rfl
  exact ⟨Z,g.up cost,fun i => hz (out i)⟩

lemma xorWord {w : S → X → Pol} (ap : Word A t p) (aq : Word A t q)
    (rel : ∀ s x i, digit (w s x) i = xor (digit (p s x) i) (digit (q s x) i)) :
    ∃ Z, Grows A Z (t*4) ∧ Word Z t w := by
  let P := fun (B : Prog input S) (i : Fin t) => B.Has (fun s x => digit (w s x) i.val)
  have mono : ∀ {B Z : Prog input S} {c}, Grows B Z c → ∀ i, P B i → P Z i :=
    fun h _ ready => h.keep ready
  obtain ⟨Z,g,h⟩ := assemble (A:=A) (b:=4) univ P mono (by
    intro B keep i _
    obtain ⟨Z,g,h⟩ := exclusive (keep (ap i)) (keep (aq i))
    refine ⟨Z,g,?_⟩; simp only [P,rel]; exact h)
  exact ⟨Z,by simpa using g,fun i => h i (mem_univ _)⟩

variable {F : Type} [Field F] (W : Binary b F)
abbrev FieldWord (A : Prog input S) (f : S → X → F) :=
  ∀ i, A.Has (fun s x => W.bits (f s x) i)

lemma polyWord {f : S → X → F} (h : FieldWord W A f) :
    Word A b (fun s x => W.poly (f s x)) := by
  intro i; have a := h i; simp only [W.read] at a; exact a

def stageCost (charge : ℕ → ℕ) (b : ℕ) := 3 * charge (2*b) + 8*b

/-- Three convolutions and two words of XORs. The reciprocal and the
    modulus are fixed when the circuit is designed. -/
theorem field_step (fast : Convolution charge) {f v : S → X → F}
    (af : FieldWord W A f) (av : FieldWord W A v) (a : S → F) :
    ∃ Z, Grows A Z (stageCost charge b) ∧
      FieldWord W Z (fun s x => a s + f s x * v s x) := by
  have pos : 0 < b := (Nat.zero_le _).trans_lt (W.size 0)
  let p := fun s x => W.poly (f s x) * W.poly (v s x)
  let q := fun s x => p s x /ₘ W.mod
  have sz (y : F) := W.size y
  have sz' (y : F) : (W.poly y).natDegree < 2*b := by have := sz y; omega
  have hp (s x) : (p s x).natDegree < 2*b := by
    apply natDegree_mul_le.trans_lt
    have := sz (f s x); have := sz (v s x); omega
  have hq (s x) : (q s x).natDegree < b := quotient_size W.monic W.degree (hp s x)
  obtain ⟨B,ab,prod⟩ := multiply fast (show 0 < 2*b by omega)
    (fun s x => sz' (f s x)) (fun s x => sz' (v s x))
    ((polyWord W af).pad (fun s x => sz _)) ((polyWord W av).pad (fun s x => sz _))
  have bp : Word B (2*b) p := fun i => prod ⟨i.val,by omega⟩
  let u := recip W.mod b
  have hu : u.natDegree < 2*b := by simp only [u,recip_degree W.monic W.degree]; omega
  obtain ⟨C,bc,hi⟩ := multiply fast (show 0 < 2*b by omega) hp
    (fun _ _ => hu) bp (fun _ => .bit (fun _ => _))
  have cq : Word C b q := by
    intro i
    have e (s x) : digit (q s x) i.val = digit (p s x * u) (i.val+2*b) :=
      quotient_digit W.monic W.degree (hp s x) _
    simp only [e]; exact hi ⟨i.val+2*b,by omega⟩
  have dm : W.mod.natDegree < 2*b := by rw [W.degree]; omega
  obtain ⟨D,cd,mq⟩ := multiply fast (show 0 < 2*b by omega)
    (fun _ _ => dm) (fun s x => (hq s x).trans (by omega))
    (A:=C) (fun _ => .bit (fun _ => _)) (cq.pad hq)
  have dp : Word D b p := fun i => cd.keep (bc.keep (bp ⟨i,by omega⟩))
  have dmul : Word D b (fun s x => W.mod * q s x) := fun i => mq ⟨i,by omega⟩
  obtain ⟨E,de,ef⟩ := xorWord (w:=fun s x => W.poly (f s x * v s x)) dp dmul (by
    intro s x i
    dsimp only; rw [W.mul,← digit_sub]
    have he : p s x %ₘ W.mod = p s x - W.mod * q s x :=
      eq_sub_of_add_eq (modByMonic_add_div (p s x) W.monic)
    exact congrArg (fun z => digit z i) he)
  have ca : Word E b (fun s _ => W.poly (a s)) := fun i => .bit (fun s => digit (W.poly (a s)) i)
  obtain ⟨Z,ez,hz⟩ := xorWord (w:=fun s x => W.poly (a s + f s x * v s x)) ca ef (by
    intro s x i; simp only [W.add,digit_add])
  refine ⟨Z,((((ab.plus bc).plus cd).plus de).plus ez).up (by unfold stageCost; omega),?_⟩
  intro i; simp only [W.read]; exact hz i
end Pub49.Fast
