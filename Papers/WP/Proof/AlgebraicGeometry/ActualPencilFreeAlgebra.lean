import Papers.WP.Proof.AlgebraicGeometry.ActualPencilStructureConstants
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Finiteness.Basic

/-! Specialization of a pencil table as a finite free commutative algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {R S : Type} [CommRing R] [CommRing S]

namespace Table

variable [Fintype ι] [DecidableEq ι] {c : Table d R} {o : ι}
    (h : Good o c) (f : MvPolynomial Bool R →+* S)

/-- The free module with multiplication specified by the table and the
choice of two elements of the scalar algebra. -/
def Carrier (_h : Good o c) (_f : MvPolynomial Bool R →+* S) := ι → S

namespace Carrier

instance instGroup : AddCommGroup (Carrier h f) := inferInstanceAs (AddCommGroup (ι → S))

instance instModule : Module S (Carrier h f) := inferInstanceAs (Module S (ι → S))

def coordinates : Carrier h f ≃ₗ[S] (ι → S) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFree : Module.Free S (Carrier h f) := Module.Free.of_equiv (coordinates h f).symm

instance instFinite : Module.Finite S (Carrier h f) := Module.Finite.equiv (coordinates h f).symm

instance instOne : One (Carrier h f) := ⟨fun i => if i = o then 1 else 0⟩

instance instMul : Mul (Carrier h f) := ⟨mult f c⟩

private theorem mul_add_aux (x y z : Carrier h f) : x * (y + z) = x * y + x * z := by
  change mult f c x (fun i => (y : ι → S) i + (z : ι → S) i) = mult f c x y + mult f c x z
  funext k
  simp only [mult, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private theorem mul_zero_aux (x : Carrier h f) : x * 0 = 0 := by
  change mult f c x 0 = 0
  funext k
  simp [mult]

instance instRing : CommRing (Carrier h f) where
  one_mul := h.unit_mult f
  mul_one x := (h.mult_swap f x _).trans (h.unit_mult f x)
  mul_comm := h.mult_swap f
  mul_assoc := h.mult_assoc f
  mul_zero := mul_zero_aux h f
  zero_mul x := (h.mult_swap f _ x).trans (mul_zero_aux h f x)
  left_distrib := mul_add_aux h f
  right_distrib x y z := by
    change mult f c (fun i => (x : ι → S) i + (y : ι → S) i) z = mult f c x z + mult f c y z
    funext k
    simp only [mult, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem smul_aux (r : S) (x y : Carrier h f) :
    r • x * y = r • (x * y) := by
  change mult f c (fun i => r * (x : ι → S) i) y = r • mult f c x y
  funext k
  simp only [mult, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

instance instAlgebra : Algebra S (Carrier h f) :=
  Algebra.ofModule (smul_aux h f) fun r x y => by rw [mul_comm, smul_aux, mul_comm]

def basis : Module.Basis ι S (Carrier h f) :=
  (Pi.basisFun S ι).map (coordinates h f).symm

end Carrier

end Table

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
