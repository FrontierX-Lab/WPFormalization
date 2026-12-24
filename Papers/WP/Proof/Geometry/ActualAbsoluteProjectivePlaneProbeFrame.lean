import Papers.WP.Proof.Geometry.ActualAbsoluteProjectivePlanePositive
import Papers.WP.Proof.Geometry.ActualGradedProjectivePositiveSectionPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveCoordinateProbe
import Papers.WP.Proof.Geometry.ActualIntrinsicMatchingBaseChange

/-! The original absolute plane's homogeneous coordinate is a unit
frame on every actual probe factoring through the corresponding affine chart. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry WP.Geometry.ProjectiveConicO1 WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.Geometry.GlobalConormal

variable (K : Type) [CommRing K] {D : Type} [CommRing D]

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev grade := MvPolynomial.homogeneousSubmodule (Fin 3) K
private abbrev coord := MvPolynomial.X (R := K) (σ := Fin 3)
private abbrev degree := MvPolynomial.isHomogeneous_X K (σ := Fin 3)
private abbrev U := coordinateOpen (grade K) (coord K)

variable (φ : K →+* D) (x : Fin 3 → D) (i : Fin 3) (hi : IsUnit (x i))

private abbrev γ := CommRingCat.ofHom (projectiveCoordinateRingHom φ x i hi)
private abbrev q := projectiveCoordinateProbe φ x i hi
private abbrev g := Spec.map (γ K (D := D) φ x i hi) ≫
  (Proj.basicOpenIsoSpec (grade K) (coord K i) (degree K i) Nat.zero_lt_one).inv

private theorem probe_factor :
    g K φ x i hi ≫ (U K i).ι = q K (D := D) φ x i hi := Category.assoc _ _ _

/-- The actual projective coordinate probe factors through its
chosen affine open with the original denominator a unit. -/
theorem absoluteLogarithmicPlaneProbe_preimage :
    ⊤ ≤ (q K (D := D) φ x i hi) ⁻¹ᵁ U K i := by
  rw [← probe_factor K φ x i hi]
  exact fun z _ => (g K φ x i hi z).property

/-- The chosen coordinate is an actual unit frame on every affine
probe where its original homogeneous value is a unit. -/
theorem absoluteLogarithmicPlaneProbe_coordinate_isIso :
    IsIso (sectionImage (q K (D := D) φ x i hi) (absoluteLogarithmicPlaneCoordinate K i)) := by
  rw [← probe_factor K φ x i hi]
  let f := g K φ x i hi ≫ (U K i).ι
  let s := actualHomogeneousCoordinateArrow (grade K) (coord K) (degree K) i
  have h := actualHomogeneousCoordinateArrow_pullback_isIso_of_factor
    (grade K) (coord K) (degree K) i (g K φ x i hi)
  let := h
  change IsIso ((unitPullbackIso f).inv ≫ (Scheme.Modules.pullback f).map s)
  infer_instance

end WP.Geometry.GlobalConormal
