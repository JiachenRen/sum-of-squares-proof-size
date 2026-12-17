import Pub49Uniform
import Pub49Decode
open Finset
noncomputable section
namespace Pub49.Fast
variable {F : Type} [Field F] {K : Type} {w b m : ℕ}
abbrev Place (K : Type) (w : ℕ) := (K × Fin w) ⊕ (Unit ⊕ K)

def pack (W : Binary b F) (pos : Place K w ≃ Fin b) (code : Input w ≃ Fin m) :
    F ≃ (K → Fin m) × Noise K where
  toFun a := (fun j => code (fun i => W.bits a (pos (.inl (j,i)))),
    W.bits a (pos (.inr (.inl ()))),fun j => W.bits a (pos (.inr (.inr j))))
  invFun y := W.bits.symm fun i => match pos.symm i with
    | .inl (j,t) => code.symm (y.1 j) t
    | .inr (.inl _) => y.2.1
    | .inr (.inr j) => y.2.2 j
  left_inv a := by
    apply W.bits.injective
    rw [Equiv.apply_symm_apply]
    funext i
    obtain ⟨j,rfl⟩ := pos.surjective i
    rcases j with ⟨k,t⟩|(_|k) <;> simp
  right_inv y := by simp

def width (d w : ℕ) := d*w + (1+d)
def samplerCost (charge : ℕ → ℕ) (r d w : ℕ) :=
  r * stageCost charge (width d w) + d * (3*(2^w-1)) + 1

variable [Fintype F] {r n d : ℕ} {charge : ℕ → ℕ}

theorem sampler_field (fast : Convolution charge) (hr : 0 < r)
    (hn : n ≤ b) (W : Binary b F) (J : Finset (Input n))
    (pos : Place (Fin d) w ≃ Fin b) (code : Input w ≃ Fin m) [Nonempty (Fin m)] :
    ∃ (a : Input (r*b) → Addr (Row J) (Fin d) (Fin m))
      (z : Input (r*b) → Row J → Noise (Fin d)) (G : Generator (readRow J) a z),
      G.cost ≤ r * stageCost charge b + d * (3*(2^w-1)) + 1 ∧
        UniformRows r a ∧ IndependentTo r z := by
  let u := encode W J
  let seed := seeds W r
  let e := pack W pos code
  let y := fun s x => sample (seed s) (u x)
  let a : Input (r*b) → Addr (Row J) (Fin d) (Fin m) :=
    fun s q => (e (y s q.1)).1 q.2
  let z := fun s x => (e (y s x)).2
  let A := Prog.empty (readRow J) (Input (r*b))
  obtain ⟨B,ab,hb⟩ := sampled W fast A u (encode_ready W J A) seed
  let f := fun s x (j : Fin d) (i : Fin w) => W.bits (y s x) (pos (.inl (j,i)))
  obtain ⟨C,bc,hc⟩ := decode_all code f (A:=B) (fun j i => hb (pos (.inl (j,i))))
  obtain ⟨Z,cz,hz⟩ := both (bc.keep (hb (pos (.inr (.inl ()))))
    )
  let G : Generator (readRow J) a z :=
    ⟨Z.len,Z.d,Z.step,(fun j t => cz.keep (hc j t)),
      hz,fun j => cz.keep (bc.keep (hb (pos (.inr (.inr j)))))⟩
  refine ⟨a,z,G,?_,block_laws u (encode_inj W J hn) hr e seed⟩
  simpa only [A,Prog.empty_len,zero_add,Fintype.card_fin] using ((ab.plus bc).plus cz).bound

theorem sampler (fast : Convolution charge) (hr : 0 < r) (hn : 0 < n)
    (fit : n ≤ width d w) (J : Finset (Input n)) :
    ∃ (a : Input (r*width d w) → Addr (Row J) (Fin d) (Fin (2^w)))
      (z : Input (r*width d w) → Row J → Noise (Fin d)) (G : Generator (readRow J) a z),
      G.cost ≤ samplerCost charge r d w ∧
        (∀ hm : 0 < 2^w, letI : Nonempty (Fin (2^w)) := ⟨⟨0,hm⟩⟩; UniformRows r a) ∧
        IndependentTo r z := by
  letI : Nonempty (Fin (2^w)) := ⟨⟨0,pow_pos (by decide) w⟩⟩
  obtain ⟨W⟩ := binary_exists (width d w) (hn.trans_le fit)
  let pos : Place (Fin d) w ≃ Fin (width d w) :=
    Fintype.equivOfCardEq (by simp [Place,width])
  let code : Input w ≃ Fin (2^w) :=
    Fintype.equivOfCardEq (by simp [Input,Cube,Fintype.card_fun])
  obtain ⟨a,z,G,h,law,ind⟩ := sampler_field fast hr fit W J pos code
  exact ⟨a,z,G,h,fun _ => law,ind⟩
end Pub49.Fast
