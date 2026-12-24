import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicUniformNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualStablePrimeLogarithmicComparisonsFromOriginal

/-! One degree bound works at every actual geometric prime of the original family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [Algebra ℚ R] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
  (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

/-- All original logarithmic powers of exponent at least two have exact positive
ordered Čech complex at every actual geometric prime of a rational affine base. -/
theorem actualStableRationalPrimeGeometricOrderedCech_uniform_positiveExact
    (hRange : 2 < 2 * g + n) (z : Spec (CommRingCat.of R)) (d : ℕ) (hd : 2 ≤ d) :
    actualOrderedCechPositiveExact
      (actualRankOnePrimeGeometricOrderedCech F.prestable.projection
        (fun i : Fin A.size => (A.opens i).val) A.frame A.covers z d) := by
  let _ : CharZero (AlgebraicClosure z.asIdeal.ResidueField) :=
    actualStablePrimeGeometricResidue_charZero z
  let G := cartesianStableFamily F (actualRankOnePrimeGeometricBase (R := R) z)
  let B := actualStablePrimeGeometricInheritedFrames F A z
  exact actualStablePrimeGeometricOrderedCech_positiveExact_of_inheritedFrames F A z d
    (actualStableGeometricLogarithmic_uniformVanishing G B hRange d hd).2

end WP.AlgebraicGeometry.MarkedCurves
