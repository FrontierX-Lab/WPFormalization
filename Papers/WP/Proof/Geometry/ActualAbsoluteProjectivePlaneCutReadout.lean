import Papers.WP.Proof.Geometry.ActualAbsoluteProjectivePlanePositive

/-! The two whole sections of the fixed positive plane line have the
actual affine coordinate coefficients on each of the three chart opens. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite
open WP.Geometry.ProjectiveConicO1 WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Gluing

namespace WP.Geometry.GlobalConormal

variable (K : Type) [CommRing K]

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev grade := MvPolynomial.homogeneousSubmodule (Fin 3) K
private abbrev coord := MvPolynomial.X (R := K) (σ := Fin 3)
private abbrev degree := MvPolynomial.isHomogeneous_X K (σ := Fin 3)

/-- A true chart of `Proj` reads `-B/Cᵢ` and `(A-C)/Cᵢ` as the two
coefficients in the actual frame supplied by its chart coordinate `Cᵢ`. -/
theorem absoluteLogarithmicPlaneComplementarySection_coefficient
    (b : Bool) (i : Fin 3) (W : (absoluteLogarithmicPlane K).Opens)
    (hW : W ≤ coordinateOpen (grade K) (coord K) i) :
    ThreeChartLineSheaf.localFrame _ _ _ (positiveUnit_cocycle (grade K) (coord K) (degree K))
      i W hW (unitSectionEquiv (absoluteLogarithmicPlane K) (absoluteLogarithmicPlanePositive K) W
        ((absoluteLogarithmicPlaneComplementarySection K b).over W)) =
      if b then ratioOn (grade K) (coord K) (degree K) W i 0 hW -
        ratioOn (grade K) (coord K) (degree K) W i 2 hW
      else -ratioOn (grade K) (coord K) (degree K) W i 1 hW := by
  let X := absoluteLogarithmicPlane K
  let L := absoluteLogarithmicPlanePositive K
  let s := homogeneousSection (grade K) (coord K) (degree K)
  let p := L.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op
  have he : unitSectionEquiv X L W ((absoluteLogarithmicPlaneComplementarySection K b).over W) =
      p (if b then s 0 - s 2 else -s 1) := by
    unfold absoluteLogarithmicPlaneComplementarySection
    rw [globalHomEquiv_over, unitSectionEquiv_restrict, Equiv.apply_symm_apply]
  rw [he]
  let E := ThreeChartLineSheaf.localFrame _ _ _
    (positiveUnit_cocycle (grade K) (coord K) (degree K)) i W hW
  have hc (j : Fin 3) : E (p (s j)) = ratioOn (grade K) (coord K) (degree K) W i j hW :=
    homogeneousSection_local (grade K) (coord K) (degree K) j i W hW
  cases b
  · change E (p (-s 1)) = -ratioOn (grade K) (coord K) (degree K) W i 1 hW
    rw [map_neg, map_neg, hc]
  · change E (p (s 0 - s 2)) =
      ratioOn (grade K) (coord K) (degree K) W i 0 hW -
        ratioOn (grade K) (coord K) (degree K) W i 2 hW
    rw [map_sub, map_sub, hc, hc]

end WP.Geometry.GlobalConormal
