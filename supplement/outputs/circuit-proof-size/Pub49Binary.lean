import Pub49Theorem
import Mathlib.FieldTheory.Finite.GaloisField
open Finset Polynomial
noncomputable section
namespace Pub49.Fast

abbrev Bin := ZMod 2
abbrev Pol := Polynomial Bin

def asBit (a : Bin) : Bool := decide (a = 1)
def digit (p : Pol) (i : ℕ) : Bool := asBit (p.coeff i)
lemma bit_injective : Function.Injective asBit := by
  intro a b
  exact (by decide : ∀ x y : ZMod 2, asBit x = asBit y → x = y) a b
lemma digit_add (p q : Pol) (i : ℕ) :
    digit (p + q) i = xor (digit p i) (digit q i) := by
  unfold digit
  rw [coeff_add]
  exact (by decide : ∀ a b : ZMod 2, asBit (a+b) = xor (asBit a) (asBit b)) _ _
lemma digit_sub (p q : Pol) (i : ℕ) :
    digit (p - q) i = xor (digit p i) (digit q i) := by
  unfold digit
  rw [coeff_sub]
  exact (by decide : ∀ a b : ZMod 2, asBit (a-b) = xor (asBit a) (asBit b)) _ _
lemma digit_zero {p : Pol} {i : ℕ} (h : p.natDegree < i) : digit p i = false := by
  rw [digit,coeff_eq_zero_of_natDegree_lt h]; decide

variable {F : Type} [Field F] {b : ℕ}

/-- Polynomial coordinates in a binary extension field. -/
structure Binary (b : ℕ) (F : Type) [Field F] where
  poly : F → Pol
  size : ∀ a, (poly a).natDegree < b
  mod : Pol
  monic : mod.Monic
  degree : mod.natDegree = b
  add : ∀ a z, poly (a+z) = poly a + poly z
  mul : ∀ a z, poly (a*z) = (poly a * poly z) %ₘ mod
  bits : F ≃ Input b
  read : ∀ a i, bits a i = digit (poly a) i.val

lemma rem_lt {p m : Pol} (mon : m.Monic) (deg : m.natDegree = b) (pos : 0 < b) :
    (p %ₘ m).natDegree < b := by
  by_cases e : p %ₘ m = 0
  · simpa [e] using pos
  · rw [←deg]; exact natDegree_lt_natDegree e (degree_modByMonic_lt p mon)

lemma makeBinary [Algebra Bin F] [Fintype F] (pb : PowerBasis Bin F)
    (dim : pb.dim = b) (pos : 0 < b) (card : Fintype.card F = 2^b) :
    Nonempty (Binary b F) := by
  let m := minpoly Bin pb.gen
  have mon : m.Monic := minpoly.monic pb.isIntegral_gen
  have deg : m.natDegree = b := pb.natDegree_minpoly.trans dim
  choose rep hx he using pb.exists_eq_aeval
  have size (a : F) : (rep a).natDegree < b := by rw [← dim]; exact hx a
  have unique (a : F) (p : Pol) (h : p.natDegree < b) (e : aeval pb.gen p = a) :
      rep a = p := by
    by_contra n
    have h0 : aeval pb.gen (rep a - p) = 0 := by rw [map_sub,e,← he a,sub_self]
    have l := natDegree_le_of_dvd (minpoly.dvd Bin pb.gen h0) (sub_ne_zero.mpr n)
    have r : (rep a - p).natDegree < b :=
      (natDegree_sub_le _ _).trans_lt (max_lt (size a) h)
    exact (not_le.mpr r) (deg.symm.le.trans l)
  let read := fun a (i : Fin b) => digit (rep a) i.val
  have bij : Function.Bijective read := by
    apply (Fintype.bijective_iff_injective_and_card read).mpr
    refine ⟨?_,by simp [card,Fintype.card_fun]⟩
    intro x y eq
    have er : rep x = rep y := by
      ext i
      by_cases h : i < b
      · exact bit_injective (congrFun eq ⟨i,h⟩)
      · rw [coeff_eq_zero_of_natDegree_lt ((size x).trans_le (not_lt.mp h)),
          coeff_eq_zero_of_natDegree_lt ((size y).trans_le (not_lt.mp h))]
    rw [he x,he y,er]
  refine ⟨⟨rep,size,m,mon,deg,?_,?_,Equiv.ofBijective read bij,fun _ _ => rfl⟩⟩
  · intro x y
    apply unique _ _ ((natDegree_add_le _ _).trans_lt (max_lt (size x) (size y)))
    rw [map_add,← he x,← he y]
  · intro x y
    apply unique _ _ (rem_lt mon deg pos)
    have eq := congrArg (aeval pb.gen) (modByMonic_add_div (rep x * rep y) mon)
    rw [map_add,map_mul,show aeval pb.gen m = 0 from minpoly.aeval _ _,zero_mul,
        add_zero,map_mul,← he x,← he y] at eq
    exact eq

lemma binary_exists (b : ℕ) (pos : 0 < b) : Nonempty (Binary b (GaloisField 2 b)) := by
  let pb := Field.powerBasisOfFiniteOfSeparable (ZMod 2) (GaloisField 2 b)
  exact makeBinary pb (pb.finrank.symm.trans (GaloisField.finrank 2 pos.ne')) pos
    (GaloisField.card 2 b pos.ne')

def recip (m : Pol) (b : ℕ) : Pol := X^(2*b) /ₘ m
lemma quotient_size {m p : Pol} (mon : m.Monic) (deg : m.natDegree = b)
    (hp : p.natDegree < 2*b) : (p /ₘ m).natDegree < b := by
  rw [natDegree_divByMonic p mon,deg]; omega
lemma recip_degree {m : Pol} (mon : m.Monic) (deg : m.natDegree = b) :
    (recip m b).natDegree = b := by
  rw [recip,natDegree_divByMonic _ mon,natDegree_X_pow,deg]; omega

/-- The high half of the second product is the exact quotient.
    Both correction terms are strictly below the cut. -/
theorem quotient_digit {m p : Pol} (mon : m.Monic) (deg : m.natDegree = b)
    (hp : p.natDegree < 2*b) (i : ℕ) :
    digit (p /ₘ m) i = digit (p * recip m b) (i + 2*b) := by
  let q := p /ₘ m
  let R : Pol := X^(2*b)
  let u := recip m b
  have pos : 0 < b := by omega
  have id : p*u + q*(R %ₘ m) = q*R + (p %ₘ m)*u := by
    calc
      _ = (p %ₘ m + m*q)*u + q*(R %ₘ m) := by rw [show p %ₘ m + m*q = p from modByMonic_add_div p mon]
      _ = q*(R %ₘ m + m*u) + (p %ₘ m)*u := by ring
      _ = _ := by rw [show R %ₘ m + m*u = R from modByMonic_add_div R mon]
  have low : (q*(R %ₘ m)).natDegree < i + 2*b := by
    apply natDegree_mul_le.trans_lt
    have hq : q.natDegree < b := quotient_size mon deg hp
    have hr : (R %ₘ m).natDegree < b := rem_lt mon deg pos
    omega
  have low' : ((p %ₘ m)*u).natDegree < i + 2*b := by
    apply natDegree_mul_le.trans_lt
    have hu : u.natDegree = b := recip_degree mon deg
    have ht : (p %ₘ m).natDegree < b := rem_lt mon deg pos
    omega
  have e := congrArg (fun t : Pol => t.coeff (i + 2*b)) id
  dsimp only at e
  rw [coeff_add,coeff_add,coeff_eq_zero_of_natDegree_lt low,
      coeff_eq_zero_of_natDegree_lt low',add_zero,add_zero] at e
  change asBit (q.coeff i) = asBit ((p*u).coeff (i+2*b))
  rw [e,show R = X^(2*b) from rfl,coeff_mul_X_pow]
end Pub49.Fast
