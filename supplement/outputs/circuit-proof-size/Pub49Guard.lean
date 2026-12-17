import Pub49Lookup
open Finset
noncomputable section
namespace Pub49
set_option linter.unusedSectionVars false
variable {N X K B S : Type} [Fintype K] [DecidableEq K] [Nonempty B] [Fintype B] [DecidableEq B]
  [Fintype S] [Nonempty S] [DecidableEq X]
variable {E : Env N X K B S}


lemma Private.op {e : Bool} {u v : Wire X K B S} {g h : Cube K → Bool}
    (a : Private E e u g) (b : Private E e v h) (o : Op) :
    Private E e (gate o u v) (fun w => o.eval (g w) (h w)) :=
  ⟨fun s x y y' h' => congrArg₂ o.eval (a.1 s x y y' h') (b.1 s x y y' h'),
    fun s x y h' => congrArg₂ o.eval (a.2 s x y h') (b.2 s x y h')⟩

lemma xorBuild {A : Tape E} (e : Bool) (i : K) (D : Finset K)
    (hd : D.Nonempty) (hi : i ∉ D) (u : A.Has (leaf E e i)) (v : A.Has (parity E e D)) :
    ∃ Z : Tape E, A.Grows Z 4 ∧ Z.Has (parity E e (insert i D)) := by
  have a := leaf_private (E := E) e i
  have b := parity_private (E := E) e D
  have h1 := (a.op b .disj).safe (balanced_gate hd hi Op.disj.eval (by decide))
  have h2 := (a.op b .conj).safe (balanced_gate hd hi Op.conj.eval (by decide))
  have h3 := ((a.op b .conj).op (a.op b .conj) .neg).safe
    (balanced_gate hd hi (fun x y => !(x && y)) (by decide))
  obtain ⟨P,gp,p⟩ := A.compute .disj u v h1 (fun _ _ _ => rfl)
  obtain ⟨Q,gq,q⟩ := P.compute .conj (gp.keep u) (gp.keep v) h2 (fun _ _ _ => rfl)
  obtain ⟨R,gr,t⟩ := Q.compute .neg q q h3 (fun _ _ _ => rfl)
  have h4 := (parity_private (E := E) e (insert i D)).safe (balanced_par (by simp))
  obtain ⟨Z,gz,z⟩ := R.compute .conj (gr.keep (gq.keep p)) t h4 (by
    intro s x y
    have id : ∀ t u : Bool, xor t u = ((t || u) && !(t && u)) := by decide
    simp only [parity,leaf,gate,Op.eval,par_insert hi,id])
  exact ⟨Z,gp.trans (gq.trans (gr.trans gz (k := 2) le_rfl) (k := 3) le_rfl) le_rfl,z⟩

lemma parityBuild {A : Tape E} (h : Loaded A) (e : Bool)
    (D : Finset K) (hd : D.Nonempty) :
    ∃ Z : Tape E, A.Grows Z (D.card * (2*Fintype.card B+7)) ∧ Z.Has (parity E e D) := by
  induction D using Finset.induction_on with
  | empty => simp at hd
  | @insert i D hi ih =>
    rw [card_insert_of_not_mem hi,add_mul,one_mul]
    by_cases d : D.Nonempty
    · obtain ⟨M,gm,m⟩ := ih d
      obtain ⟨P,gp,p⟩ := leafBuild (h.extend gm) e i
      obtain ⟨Z,gz,z⟩ := xorBuild e i D d hi p (gp.keep m)
      exact ⟨Z,gm.trans (gp.trans gz (k := 2*Fintype.card B+7) (by omega)) le_rfl,z⟩
    · have a := not_nonempty_iff_eq_empty.mp d
      subst D
      obtain ⟨Z,g,z⟩ := leafBuild h e i
      have eq : parity E e (insert i ∅) = leaf E e i := by
        funext s x y; exact par_single i _
      rw [eq,card_empty,zero_mul]
      exact ⟨Z,g.trans Z.refl (by omega),z⟩

lemma active_sign (e : Bool) (s : S) (x : X) (y : Cube (K × B)) (h : (E.noise s x).1 = e) :
    pm (parity E e univ s x y) = ch (addr (E.hash s) x) y := by
  unfold parity
  rw [par_sign]
  unfold ch addr
  rw [prod_image]
  · simp [leaves,h]
  · intro i _ j _ a; exact congrArg Prod.fst a

def guarded (E : Env N X K B S) (e : Bool) : Wire X K B S :=
  fixed fun s x => (decide ((E.noise s x).1 = e)) && E.target x

/-- Only the active guarded AND may be inconsistent. Both inputs are honest. -/
lemma guardBuild {A : Tape E} (h : Loaded A) (e : Bool) (ne : (univ : Finset K).Nonempty) :
    ∃ Z : Tape E, A.Grows Z (Fintype.card K * (2*Fintype.card B+7)+1) ∧
      Z.Has (guarded E e) := by
  obtain ⟨M,gm,m⟩ := parityBuild h e univ ne
  rw [card_univ] at gm
  have step : Step E M.out M.len (guarded E e) := by
    refine ⟨Safe.fixedWire _,.conj,_,_,gm.keep (h.flag e),m,?_⟩
    intro s x
    by_cases he : (E.noise s x).1 = e
    · right
      refine ⟨x,1/2,?_⟩
      intro y
      dsimp only
      rw [← active_sign e s x y he,pm_bit,pm_bit]
      simp only [guarded,enable,fixed,Op.eval,decide_eq_true he,Bool.true_and]
      ring
    · left; funext y; simp [guarded,enable,fixed,Op.eval,he]
  obtain ⟨Z,g,z⟩ := M.step step
  exact ⟨Z,gm.trans g le_rfl,z⟩

def answer (E : Env N X K B S) : Wire X K B S := fixed (fun _ x => E.target x)
def extra (K B : Type) [Fintype K] [Fintype B] : ℕ :=
  2*(Fintype.card K*(2*Fintype.card B+7)+1)
lemma guards {A : Tape E} (h : Loaded A) (ne : (univ : Finset K).Nonempty) :
    ∃ M : Tape E, A.Grows M (extra K B) ∧ Step E M.out M.len (answer E) := by
  obtain ⟨P,gp,p⟩ := guardBuild h false ne
  obtain ⟨M,gm,m⟩ := guardBuild (h.extend gp) true ne
  refine ⟨M,gp.trans gm (by unfold extra; omega), Safe.fixedWire _,.disj,_,_,gm.keep p,m,?_⟩
  intro s x
  left
  funext y
  cases b : (E.noise s x).1 <;> simp [guarded,answer,fixed,b,Op.eval]

lemma finish {A : Tape E} (g : Step E A.out A.len (answer E)) (k : ℕ) :
    ∃ M : Tape E, M.len = A.len+k+1 ∧ M.out (A.len+k) = answer E := by
  induction k generalizing A with
  | zero => exact ⟨A.push g,rfl,Function.update_same _ _ _⟩
  | succ k ih =>
    have b : Step E A.out A.len (fixed (fun _ _ => false)) := by
      refine ⟨Safe.fixedWire _,.conj,_,_,.fixedBit (fun _ => false),.fixedBit (fun _ => false),?_⟩
      exact fun _ _ => Or.inl (by ext; simp [Op.eval,fixed])
    have w : Step E (A.push b).out (A.push b).len (answer E) := by
      obtain ⟨o,u,v,hu,hv,ok⟩ := g.source
      have keep : ∀ {t}, A.Has t → (A.push b).Has t :=
        fun a => a.extend (Nat.le_succ _) fun i hi => Function.update_noteq hi.ne _ _
      exact ⟨g.safe,o,u,v,keep hu,keep hv,ok⟩
    obtain ⟨M,l,q⟩ := ih w
    have a : (A.push b).len = A.len + 1 := rfl
    rw [a, show A.len + 1 + k = A.len+k.succ by omega] at l q
    exact ⟨M,l,q⟩
end Pub49
