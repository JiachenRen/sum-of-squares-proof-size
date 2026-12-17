import Pub49Sample
open Finset
noncomputable section
namespace Pub49.Fast
variable {S T : Type} [Fintype S] [Fintype T]

lemma mean_change (e : S ≃ T) (g : T → ℝ) : mean (fun s => g (e s)) = mean g := by
  unfold mean
  rw [Fintype.card_congr e, Fintype.sum_equiv e (fun s => g (e s)) g (fun _ => rfl)]

lemma mean_swap (g : S → T → ℝ) :
    mean (fun s => mean (g s)) = mean (fun t => mean (fun s => g s t)) := by
  simp only [mean,← sum_div]
  rw [sum_comm]; ring

variable {X F : Type} [Field F] [Fintype F] [DecidableEq X] [Fintype X] {r b : ℕ}
def seeds (W : Binary b F) (r : ℕ) : Input (r*b) ≃ (Fin r → F) :=
  Fintype.equivOfCardEq (by
    rw [show Fintype.card (Fin r → F) = (Fintype.card F)^r by simp [Fintype.card_fun],
        Fintype.card_congr W.bits]
    simp [Input,Cube,Fintype.card_fun,mul_comm r b,pow_mul])

/-- Translation of the coefficient tuple realizes every local translate
    of the output. Averaging over translates gives exact uniformity. -/
theorem uniform_sample (u : X → F) (inj : Function.Injective u) (hr : 0 < r)
    (J : Finset X) (hj : J.card ≤ r) (g : (X → F) → ℝ)
    (loc : ∀ p q, (∀ x ∈ J, p x = q x) → g p = g q) :
    mean (fun a : Fin r → F => g (fun x => sample a (u x))) = mean g := by
  let h := fun (a : Fin r → F) (x : X) => sample a (u x)
  have translate (v : X → F) :
      mean (fun a => g (h a + v)) = mean (fun a => g (h a)) := by
    obtain ⟨c,hc⟩ := interpolate u inj hr J hj v
    rw [← mean_change (Equiv.addRight c) (fun a => g (h a))]
    congr 1; funext a; apply loc
    intro x hx
    change sample a (u x) + v x = sample (a+c) (u x)
    rw [sample_add,hc x hx]
  calc
    _ = mean (fun v : X → F => mean fun a => g (h a + v)) := by
      simp only [translate,mean_const]
    _ = mean (fun a => mean fun v => g (h a + v)) :=
      mean_swap (fun (v : X → F) a => g (h a + v))
    _ = mean g := by
      have e (a) : mean (fun v => g (h a + v)) = mean g := mean_change (Equiv.addLeft (h a)) g
      simp only [e,mean_const]

variable {K B : Type} [Fintype K] [DecidableEq K] [Fintype B] [Nonempty B]

def blocks (X : Type) (e : F ≃ (K → B) × Noise K) :
    (X → F) ≃ Addr X K B × (X → Noise K) where
  toFun p := (fun q => (e (p q.1)).1 q.2,fun x => (e (p x)).2)
  invFun v x := e.symm (fun j => v.1 (x,j),v.2 x)
  left_inv p := by funext x; simp
  right_inv v := by rcases v with ⟨a,z⟩; simp

theorem block_laws (u : X → F) (inj : Function.Injective u) (hr : 0 < r)
    (e : F ≃ (K → B) × Noise K) (seed : S ≃ (Fin r → F)) :
    UniformRows r (fun s q => (e (sample (seed s) (u q.1))).1 q.2) ∧
    IndependentTo r (fun s x => (e (sample (seed s) (u x))).2) := by
  have law (J : Finset X) (hj : J.card ≤ r) (g : (Addr X K B × (X → Noise K)) → ℝ)
      (loc : ∀ p q : X → F, (∀ x ∈ J, p x = q x) → g (blocks X e p) = g (blocks X e q)) :
      mean (fun s => g (blocks X e (fun x => sample (seed s) (u x)))) = mean g := by
    rw [mean_change seed (fun a => g (blocks X e (fun x => sample a (u x)))),
      uniform_sample u inj hr J hj (fun v => g (blocks X e v)) loc,mean_change]
  constructor
  · intro J hj g loc
    have h := law J hj (fun v => g v.1) (by
      intro p q eq
      apply loc
      rintro ⟨x,j⟩ hx
      change (e (p x)).1 j = (e (q x)).1 j
      rw [eq x (mem_product.mp hx).1])
    rw [mean_prod (fun v : Addr X K B × (X → Noise K) => g v.1)] at h
    simp only [mean_const] at h
    exact h
  · intro J hj p
    let f := fun z : X → Noise K => mark (∀ x ∈ J, p x (z x))
    have h := law J hj (fun v => f v.2) (by
      intro y z eq
      change mark (∀ x ∈ J, p x (e (y x)).2) = mark (∀ x ∈ J, p x (e (z x)).2)
      congr 1; apply propext
      constructor <;> intro a x hx
      · rw [← eq x hx]; exact a x hx
      · rw [eq x hx]; exact a x hx)
    rw [mean_prod (fun v : Addr X K B × (X → Noise K) => f v.2)] at h
    simp only [mean_const] at h
    exact h.trans (uniform_independent r J hj p)
end Pub49.Fast
