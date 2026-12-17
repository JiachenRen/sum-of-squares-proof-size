import Pub49Gates
open Finset
noncomputable section
namespace Pub49
set_option linter.unusedSectionVars false
variable {N X K B S : Type} [Fintype K] [DecidableEq K] [Nonempty B] [Fintype B] [DecidableEq B]
  [Fintype S] [Nonempty S] [DecidableEq X]
variable {E : Env N X K B S}


def matchBit (E : Env N X K B S) (j : K) (b : B) : Wire X K B S :=
  fixed (fun s x => decide (E.hash s (x,j) = b))
def enable (E : Env N X K B S) (e : Bool) : Wire X K B S :=
  fixed (fun s x => decide ((E.noise s x).1 = e))
def dummy (E : Env N X K B S) (j : K) : Wire X K B S :=
  fixed (fun s x => (E.noise s x).2 j)
structure Loaded (A : Tape E) : Prop where
  decoded : ∀ j b, A.Has (matchBit E j b)
  flag : ∀ e, A.Has (enable E e)
  bits : ∀ j, A.Has (dummy E j)
lemma Loaded.extend {A Z : Tape E} {k : ℕ} (a : Loaded A) (h : A.Grows Z k) : Loaded Z :=
  ⟨fun j b => h.keep (a.decoded j b),fun e => h.keep (a.flag e),fun j => h.keep (a.bits j)⟩

def lookupPart (E : Env N X K B S) (j : K) (D : Finset B) : Wire X K B S :=
  fun s x y => if E.hash s (x,j) ∈ D then y (j,E.hash s (x,j)) else false
def takeBit (E : Env N X K B S) (j : K) : Wire X K B S :=
  fun s x y => y (j,E.hash s (x,j))

lemma lookupSafe (j : K) (D : Finset B) : Safe E (lookupPart E j D) := by
  intro x
  apply Exposed.point
  intro s
  by_cases h : E.hash s (x,j) ∈ D
  · right; exact ⟨(j,E.hash s (x,j)),fun y => if_pos h⟩
  · left; intro y y'; simp [lookupPart,h]

lemma gateOne {c : S → X → Bool} {w : Wire X K B S}
    (h : ∀ s x, ∃ i, ∀ y, w s x y = y i) :
    Safe E (gate .conj (fixed c) w) := by
  intro x
  apply Exposed.point
  intro s
  obtain ⟨i,hi⟩ := h s x
  cases ce : c s x
  · left; simp [gate,Op.eval,fixed,ce]
  · right; exact ⟨i,fun y => by simp [gate,Op.eval,fixed,ce,hi]⟩

lemma lookupBuild {A : Tape E} (h : Loaded A) (j : K) (D : Finset B) :
    ∃ Z : Tape E, A.Grows Z (2*D.card) ∧ Z.Has (lookupPart E j D) := by
  induction D using Finset.induction_on with
  | empty =>
    have e : lookupPart E j ∅ = fixed (fun _ _ => false) := by
      funext s x y; simp [lookupPart,fixed]
    rw [e,card_empty,mul_zero]
    exact ⟨A,A.refl,.fixedBit (fun _ => false)⟩
  | @insert b D hb ih =>
    obtain ⟨M,g,m⟩ := ih
    let u := gate .conj (matchBit E j b) (memory (j,b))
    have hu : Safe E u := gateOne (fun _ _ => ⟨(j,b),fun _ => rfl⟩)
    obtain ⟨P,g',p⟩ := M.compute .conj (g.keep (h.decoded j b)) (.slot (j,b)) hu
      (fun _ _ _ => rfl)
    have e : ∀ s x y, lookupPart E j (insert b D) s x y =
        Op.disj.eval (u s x y) (lookupPart E j D s x y) := by
      intro s x y
      by_cases a : E.hash s (x,j) = b
      · simp [u,gate,matchBit,fixed,lookupPart,Op.eval,a,hb,memory]
      · simp [u,gate,matchBit,fixed,lookupPart,Op.eval,a]
    obtain ⟨Z,g'',q⟩ := P.compute .disj p (g'.keep m) (lookupSafe j _) e
    rw [card_insert_of_not_mem hb]
    exact ⟨Z, g.trans (g'.trans g'' (k := 2) le_rfl) (by omega),q⟩

/-- If an entire parity computation is inactive, every intermediate signal
    has a balanced dummy table. On an active row all touched slots lie in addr. -/
def Private (E : Env N X K B S) (e : Bool) (w : Wire X K B S) (g : Cube K → Bool) :=
  (∀ s x y y', (∀ i ∈ addr (E.hash s) x, y i = y' i) → w s x y = w s x y') ∧
  ∀ s x y, (E.noise s x).1 ≠ e → w s x y = g (E.noise s x).2

lemma Private.safe {e : Bool} {w : Wire X K B S} {g : Cube K → Bool}
    (a : Private E e w g) (bal : Balanced g) : Safe E w := by
  intro x
  refine Exposed.row x (fun s y z => a.1 s x y z) (misses e g) (miss_cost e bal) ?_
  intro s y
  by_cases h : (E.noise s x).1 = e
  · exact Or.inl h
  · exact Or.inr (a.2 s x y h).symm

def leaves (E : Env N X K B S) (e : Bool) (s : S) (x : X) (y : Cube (K × B)) : Cube K :=
  if (E.noise s x).1 = e then fun j => y (j,E.hash s (x,j)) else (E.noise s x).2
def parity (E : Env N X K B S) (e : Bool) (D : Finset K) : Wire X K B S :=
  fun s x y => par D (leaves E e s x y)
def leaf (E : Env N X K B S) (e : Bool) (j : K) : Wire X K B S :=
  fun s x y => leaves E e s x y j
lemma parity_private (e : Bool) (D : Finset K) : Private E e (parity E e D) (par D) := by
  constructor
  · intro s x y y' h
    apply par_congr
    intro j _
    unfold leaves
    split
    · exact h (j,E.hash s (x,j)) ((mem_addr (E.hash s) x j _).mpr rfl)
    · rfl
  · intro s x y h; simp [parity,leaves,h]
lemma leaf_private (e : Bool) (j : K) : Private E e (leaf E e j) (fun w => w j) := by
  have t := parity_private (E := E) e {j}
  rw [show parity E e {j} = leaf E e j from funext fun s => funext fun x =>
    funext fun y => par_single j _,show par {j} = fun w => w j from funext (par_single j)] at t
  exact t

lemma leafBuild {A : Tape E} (h : Loaded A) (e : Bool) (j : K) :
    ∃ Z : Tape E, A.Grows Z (2*Fintype.card B+3) ∧ Z.Has (leaf E e j) := by
  obtain ⟨M,g,m⟩ := lookupBuild h j univ
  have t : lookupPart E j univ = takeBit E j := by
    funext s x y; simp [lookupPart,takeBit]
  rw [t] at m
  let u := gate .conj (enable E e) (takeBit E j)
  have hu : Safe E u := gateOne (fun s x => ⟨(j,E.hash s (x,j)),fun _ => rfl⟩)
  obtain ⟨P,gp,p⟩ := M.compute .conj (g.keep (h.flag e)) m hu (fun _ _ _ => rfl)
  let v := gate .conj (enable E (!e)) (dummy E j)
  have hv : Safe E v := Safe.fixedWire
    (fun s x => Op.conj.eval (decide ((E.noise s x).1 = !e)) ((E.noise s x).2 j))
  obtain ⟨Q,gq,q⟩ := P.compute .conj (gp.keep (g.keep (h.flag (!e))))
    (gp.keep (g.keep (h.bits j))) hv (fun _ _ _ => rfl)
  have bal : Balanced (fun w : Cube K => w j) := by
    rw [← show par {j} = fun w => w j from funext (par_single j)]
    exact balanced_par (by simp)
  have a : ∀ s x y, leaf E e j s x y = Op.disj.eval (u s x y) (v s x y) := by
    intro s x y
    cases e <;> cases w : (E.noise s x).1 <;>
      simp [leaf,leaves,gate,u,v,enable,takeBit,dummy,fixed,Op.eval,w]
  obtain ⟨Z,gz,z⟩ := Q.compute .disj (gq.keep p) q ((leaf_private e j).safe bal) a
  rw [card_univ] at g
  exact ⟨Z,g.trans (gp.trans (gq.trans gz (k := 2) le_rfl) (k := 3) le_rfl) le_rfl,z⟩
end Pub49
