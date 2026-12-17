import Pub49Syntax
open Finset
noncomputable section
namespace Pub49
set_option linter.unusedSectionVars false
variable {N X K B S : Type} [Fintype K] [DecidableEq K] [Nonempty B] [Fintype B] [DecidableEq B]
  [Fintype S] [Nonempty S] [DecidableEq X]
variable {E : Env N X K B S}

variable {V : Type} [DecidableEq V] {L : ℕ} {M : Finset (Mon V)}

/-- Each long product is allowed an arbitrary linear combination of products
    of at most L additional literals, as in the stronger statement in §2. -/
inductive Space (M : Finset (Mon V)) (L : ℕ) : Fn V → Prop
  | atom (m t : Mon V) (hm : m ∈ M ∨ m = ∅) (ht : t.card ≤ L) :
      Space M L (val m * val t)
  | sum {a b} : Space M L a → Space M L b → Space M L (a+b)
  | scale (c : ℝ) {a} : Space M L a → Space M L (fun y => c*a y)

structure Functional (V : Type) where
  F : Fn V → ℝ
  add : ∀ f g, F (f+g) = F f + F g
  scale : ∀ c f, F (fun y => c * f y) = c * F f
  one : F 1 = 1

def Witness (M : Finset (Mon V)) (L : ℕ) (eqs : Fn V → Prop) (F : Functional V) :=
  (∀ v, Space M L v → 0 ≤ F.F (v*v)) ∧
    ∀ p, eqs p → ∀ v, Space M L v → F.F (v*p) = 0

lemma touch {v : S → Cube (K × B) → Cube V}
    (ex : ∀ w, Exposed (fun s => addr (E.hash s)) E.noise (fun s y => v s y w))
    (s : S) (f : Freeze (K × B)) (w : V) :
    ∃ D : Finset (K × B), D.card ≤ Fintype.card K ∧
      ∀ y y', (∀ i ∈ D, y i = y' i) → sub v (s,f) y w = sub v (s,f) y' w := by
  cases ex w with
  | point h =>
    rcases h s with c|⟨i,hi⟩
    · exact ⟨∅,by simp,fun _ _ _ => c _ _⟩
    · have ne : Nonempty K := ⟨i.1⟩
      exact ⟨{i}, by rw [card_singleton]; exact Fintype.card_pos,
        fun y y' p => by simp only [sub,hi,clamp,p i (mem_singleton_self _)]⟩
  | row x loc _ _ _ =>
    refine ⟨_,addr_card (E.hash s) x,?_⟩
    intro y y' p
    apply loc s
    intro i hi
    simp only [clamp,p _ hi]

lemma Space.reduce {v : S → Cube (K × B) → Cube V}
    (ex : ∀ w, Exposed (fun s => addr (E.hash s)) E.noise (fun s y => v s y w))
    (s : S) (f : Freeze (K × B)) (hd : 16 ≤ Fintype.card K)
    (red : ∀ m ∈ M, Reduced (sub v (s,f)) (L * Fintype.card K + 8*L) m)
    {a : Fn V} (h : Space M L a) :
    Low (4*L*Fintype.card K) (pull (sub v (s,f)) a) := by
  induction h with
  | atom m t hm ht =>
    have h : Reduced (sub v (s,f)) (L * Fintype.card K + 8*L) m := by
      rcases hm with h|rfl
      · exact red _ h
      · exact ⟨∅,by simp,fun _ _ _ => by simp [pull,val_empty]⟩
    apply (h.extra (touch ex s f) t).mono
    nlinarith [Nat.mul_le_mul_left L hd,Nat.mul_le_mul_right (Fintype.card K) ht]
  | sum _ _ a b => exact a.add b
  | scale c _ a => exact a.scale c

variable [Fintype X] [DecidableEq N] [Nonempty N] {r n g : ℕ}
theorem tape_functional (law : UniformRows r E.hash) (coins : IndependentTo r E.noise)
    (hx : Fintype.card X ≤ 2^n) (hd : Fintype.card K = 16*(n+1))
    (room : 64*r ≤ Fintype.card B) (hr : 65536 ≤ r)
    (A : Tape E) (last : ∀ i : Fin A.len, i.val + 1 = A.len → A.out i.val = answer E)
    (M : Finset (Mon (Var N X A.len))) (size : M.card^32 ≤ 2^(r/1024)) :
    ∃ F, Witness M (r/1024) (Equation E.input E.target A.len) F := by
  let t : Net A := fun i => Classical.choice (node_exists A i)
  obtain ⟨s,f,h,red⟩ := simultaneous law.law coins hx hd room hr (v := install t) (every_wire t) M size
  let R := fun x => live f (addr (E.hash s) x)
  let sig := fun x => xor (fixedSign (addr (E.hash s) x) f) (E.target x)
  let w := weight R sig r
  let u := sub (install t) (s,f)
  have one : phi w 1 = 1 := by
    rw [← ch_empty,phi_ch]; exact h.unit sig
  let F : Functional (Var N X A.len) := ⟨fun p => phi w (pull u p),
    fun p q => phi_add w (pull u p) (pull u q),fun c p => phi_scale w c (pull u p),one⟩
  have b : 16 * (4*(r/1024)*Fintype.card K) ≤ r*Fintype.card K := by
    have a : 64 * (r/1024) ≤ r := by omega
    nlinarith [Nat.mul_le_mul_right (Fintype.card K) a]
  have d : Fintype.card K ≤ 4*(r/1024)*Fintype.card K := by
    have a : 1 ≤ 4*(r/1024) := by omega
    simpa using Nat.mul_le_mul_right (Fintype.card K) a
  have low := fun p (hp : Space M (r/1024) p) =>
    Space.reduce (v := install t) (E := E) (every_wire t) s f (by omega) red hp
  exact ⟨F,fun v hv => h.psd sig b (low v hv),fun p hp v hv =>
    h.annihilate sig b d (by omega) (low v hv)
      (g := pull u p) ((every_equation t last hp s).freeze f)⟩

theorem common_functional (input : X → N → Bool) (a : S → Addr X K B)
    (z : S → X → Noise K) (G : Generator input a z)
    (law : UniformRows r a) (coins : IndependentTo r z)
    (hx : Fintype.card X ≤ 2^n) (hd : Fintype.card K = 16*(n+1))
    (room : 64*r ≤ Fintype.card B) (hr : 65536 ≤ r)
    (budget : G.cost + extra K B + 1 ≤ g)
    (f : X → Bool) (M : Finset (Mon (Var N X g))) (size : M.card^32 ≤ 2^(r/1024)) :
    ∃ F, Witness M (r/1024) (Equation input f g) F := by
  let E : Env N X K B S := ⟨input,a,z,f⟩
  obtain ⟨A,c,h⟩ := compile (E := E) G
  have ne : (univ : Finset K).Nonempty := card_pos.mp (by rw [card_univ,hd];omega)
  obtain ⟨W,u,v⟩ := guards h ne
  have le := u.size
  obtain ⟨Z,e,q⟩ := finish v (g - (W.len+1))
  have l : Z.len = g := by omega
  have t := tape_functional (E := E) law coins hx hd room hr Z (by
    intro i hi
    rw [show i.val = W.len + (g - (W.len+1)) by omega]
    exact q)
  rw [l] at t
  exact t M size
end Pub49
