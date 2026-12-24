import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionResidueDivisorH1
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechDegreeOne
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleOrderedCechLift

/-! The degree-one vanishing on the original ordered cover of each actual
trinion fibre. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} (F : PointedRationalStableFamily S 3)
  (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S)

private abbrev G := cartesianStableFamily (actualGenusZeroTrinionStableMarkedFamily F) y
private abbrev X := (G F K y).prestable.curve
private abbrev M := (affineGroundModuleSheafFunctor (G F K y).prestable.projection).obj
  (actualSingleMarkDivisorLine (G F K y) 2)

set_option maxHeartbeats 1150000 in
-- The coefficient sheaf is that of the actual Cartesian fibre's Cartier line.
/-- The actual ordered finite Čech cochains on a trinion fibre are exact at
positive degree one for the original third-mark positive Cartier line. -/
theorem actualGenusZeroTrinionFibre_orderedCech_exact_one {m : ℕ}
    (U : Fin m → (X F K y).Opens) (hU : iSup U = ⊤) :
    let C := actualFiniteOrderedCechComplex (M F K y) U
    Function.Exact (fun x : C.X 0 => C.d 0 1 x) (fun x : C.X 1 => C.d 1 2 x) := by
  let := structureHasExt (X F K y)
  exact actualFiniteOrderedCech_exact_one_of_nativeH1_zero (M F K y) U hU
    (actualGenusZeroTrinionFibre_positiveDivisor_H1_zero F K y)

/-- A two-open cover of the actual trinion fibre has no remaining positive
ordered Čech obstruction for the original third-mark positive Cartier line. -/
theorem actualGenusZeroTrinionFibre_orderedCech_positiveExact_of_twoOpen {m : ℕ}
    (U : Fin m → (X F K y).Opens) (hU : iSup U = ⊤) (hm : m ≤ 2) :
    actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex (M F K y) U) := by
  let C := actualFiniteOrderedCechComplex (M F K y) U
  intro j
  cases j with
  | zero => exact actualGenusZeroTrinionFibre_orderedCech_exact_one F K y U hU
  | succ j =>
    let : Subsingleton (C.X (j + 2)) :=
      actualFiniteOrderedCechComplex_bounded (M F K y) U (j + 2) (by omega)
    intro x
    have hx : x = 0 := Subsingleton.elim _ _
    constructor
    · intro _
      exact ⟨0, (map_zero (C.d (j + 1) (j + 2)).hom).trans hx.symm⟩
    · intro _
      rw [hx]
      exact map_zero (C.d (j + 2) (j + 3)).hom

end WP.AlgebraicGeometry.MarkedCurves
