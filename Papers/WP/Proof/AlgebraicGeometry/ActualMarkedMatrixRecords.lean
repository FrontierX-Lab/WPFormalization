import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitrarySections
import Mathlib.Data.Matrix.Mul

/-! The column equations for the marked action on the original section spaces. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {g n : ℕ} (F H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

variable {r s : ℕ} (u : Fin r → ringOf F) (v : Fin s → ringOf H)

/-- The columns in the section ring are the actual transported generators on the
specified affine test scheme. -/
def actualMarkedMatrixRecords
    (a : cartesianStableFamily F (Spec.algebraMap R S) ≅
      cartesianStableFamily H (Spec.algebraMap R S))
    (X : Matrix (Fin s) (Fin r) S) : Prop :=
  ∀ i, forward a (pull F (Spec.algebraMap R S) (u i)) =
    ∑ k, algebraMap S (ringOf (cartesianStableFamily H (Spec.algebraMap R S))) (X k i) *
      pull H (Spec.algebraMap R S) (v k)

end WP.AlgebraicGeometry.MarkedCurves
