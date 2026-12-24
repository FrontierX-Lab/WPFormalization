import Papers.WP.Proof.AlgebraicGeometry.ActualProjDegreeZeroUnitChart
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassAffineChartIsomorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassAffineCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveRescaling

/-! Coordinate readout of the original marked projective rescaling on the Z chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousIdeal
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {K : Type} [CommRing K] {A B A' B' : K}

/-- The original projective rescaling as an isomorphism of the two
actual pointed families over the coefficient ring. -/
def projectiveRescaleMarkedCubicIso (u : Kˣ)
    (hA : (u : K) ^ 4 * A = A') (hB : (u : K) ^ 6 * B = B') :
    MarkedCubicIso K A B A' B' :=
  ⟨projectiveRescaleOfCoefficients u A B A' B' hA hB,
    projectiveRescaleOfCoefficients_toBase u A B A' B' hA hB,
    fun _ => projectiveRescaleOfCoefficients_mark u A B A' B' hA hB⟩

private theorem projectiveRescale_affineRingCoordinates (u : Kˣ)
    (hA : (u : K) ^ 4 * A = A') (hB : (u : K) ^ 6 * B = B') :
    let e := projectiveRescaleMarkedCubicIso u hA hB
    let r := markedCubicIso_affineRingEquiv K A B A' B' e
    r (chartCoordinate K A' B' 2 0) = chartGround K A B 2 ((u : K) ^ 2) *
      chartCoordinate K A B 2 0 ∧
    r (chartCoordinate K A' B' 2 1) = chartGround K A B 2 ((u : K) ^ 3) *
      chartCoordinate K A B 2 1 := by
  let e := projectiveRescaleMarkedCubicIso u hA hB
  let r := markedCubicIso_affineRingEquiv K A B A' B' e
  let f := projectiveRescaleGradedMap u A B A' B' hA hB
  let hf := WP.Geometry.SurjectiveGradedProj.relevant f
    (projectiveRescaleGradedMap_surjective u A B A' B' hA hB)
  have hChart : Spec.map (CommRingCat.ofHom r.toRingHom) ≫ intoCurve K A' B' 2 =
      intoCurve K A B 2 ≫ Proj.map f hf := by
    change Spec.map (Spec.preimage (markedCubicIso_affine K A B A' B' e).hom) ≫
      intoCurve K A' B' 2 = intoCurve K A B 2 ≫ Proj.map f hf
    rw [Spec.map_preimage, markedCubicIso_affine_comp]
    change intoCurve K A B 2 ≫ (projectiveRescaleOfCoefficients u A B A' B' hA hB).hom = _
    rw [projectiveRescaleOfCoefficients_hom]
  let i := algebraMap K (grading K A B 0)
  let c := i ((↑u⁻¹ : K) ^ 3)
  have hc : IsUnit c := ((u⁻¹).isUnit.pow 3).map i
  have hZ : f (variableClass K A' B' 2) =
      variableClass K A B 2 * (c : CoordinateRing K A B) :=
    (projectiveRescaleGradedMap_Z u A B A' B' hA hB).trans (mul_comm _ _)
  have hMulX : (u : K) ^ 2 * (↑u⁻¹ : K) ^ 3 = (↑u⁻¹ : K) := by
    calc
      _ = ((u : K) * (↑u⁻¹ : K)) ^ 2 * (↑u⁻¹ : K) := by ring
      _ = _ := by rw [u.mul_inv, one_pow, one_mul]
  have hMulY : (u : K) ^ 3 * (↑u⁻¹ : K) ^ 3 = 1 := by
    rw [← mul_pow, u.mul_inv, one_pow]
  have hRatioX : (↑(i ((u : K) ^ 2)) : CoordinateRing K A B) *
      (c : CoordinateRing K A B) = (↑(i (↑u⁻¹ : K)) : CoordinateRing K A B) := by
    change algebraMap K (CoordinateRing K A B) ((u : K) ^ 2) *
      algebraMap K (CoordinateRing K A B) ((↑u⁻¹ : K) ^ 3) =
      algebraMap K (CoordinateRing K A B) (↑u⁻¹ : K)
    rw [← map_mul, hMulX]
  have hRatioY : (↑(i ((u : K) ^ 3)) : CoordinateRing K A B) *
      (c : CoordinateRing K A B) = (↑(1 : grading K A B 0) : CoordinateRing K A B) := by
    change algebraMap K (CoordinateRing K A B) ((u : K) ^ 3) *
      algebraMap K (CoordinateRing K A B) ((↑u⁻¹ : K) ^ 3) = 1
    rw [← map_mul, hMulY, map_one]
  have hxRead := gradedChart_pullback_fraction f hf
    (variableClass_degree_one K A' B' 2) (variableClass_degree_one K A' B' 0)
    (variableClass_degree_one K A B 2) (variableClass_degree_one K A B 0)
    c (i ((u : K) ^ 2)) (i (↑u⁻¹ : K)) hc hZ
    (projectiveRescaleGradedMap_X u A B A' B' hA hB) hRatioX r.toRingHom hChart
  have hyRead := gradedChart_pullback_fraction f hf
    (variableClass_degree_one K A' B' 2) (variableClass_degree_one K A' B' 1)
    (variableClass_degree_one K A B 2) (variableClass_degree_one K A B 1)
    c (i ((u : K) ^ 3)) 1 hc hZ
    ((projectiveRescaleGradedMap_Y u A B A' B' hA hB).trans (one_mul _).symm)
    hRatioY r.toRingHom hChart
  exact ⟨hxRead, hyRead⟩

/-- The actual projective rescaling pulls the original affine x-coordinate
back to its weight-two multiple. -/
theorem projectiveRescale_affineX (u : Kˣ)
    (hA : (u : K) ^ 4 * A = A') (hB : (u : K) ^ 6 * B = B') :
    markedCubicIso_affineAlgEquiv K A B A' B' (projectiveRescaleMarkedCubicIso u hA hB)
        (zChartAlgebraX A' B') =
      algebraMap K (zChartAlgebra A B) ((u : K) ^ 2) * zChartAlgebraX A B := by
  let e := projectiveRescaleMarkedCubicIso u hA hB
  let r := markedCubicIso_affineRingEquiv K A B A' B' e
  have hx := (projectiveRescale_affineRingCoordinates u hA hB).1
  have hX' : zChartEquiv K A' B' (chartCoordinate K A' B' 2 0) = zChartAlgebraX A' B' :=
    zChartEquiv_coordinate_overRing K A' B' 0
  have hX : zChartEquiv K A B (chartCoordinate K A B 2 0) = zChartAlgebraX A B :=
    zChartEquiv_coordinate_overRing K A B 0
  change zChartEquiv K A B (r ((zChartEquiv K A' B').symm (zChartAlgebraX A' B'))) = _
  rw [← hX', RingEquiv.symm_apply_apply, hx, map_mul, zChartEquiv_ground, hX]

/-- The actual projective rescaling pulls the original affine y-coordinate
back to its weight-three multiple. -/
theorem projectiveRescale_affineY (u : Kˣ)
    (hA : (u : K) ^ 4 * A = A') (hB : (u : K) ^ 6 * B = B') :
    markedCubicIso_affineAlgEquiv K A B A' B' (projectiveRescaleMarkedCubicIso u hA hB)
        (zChartAlgebraY A' B') =
      algebraMap K (zChartAlgebra A B) ((u : K) ^ 3) * zChartAlgebraY A B := by
  let e := projectiveRescaleMarkedCubicIso u hA hB
  let r := markedCubicIso_affineRingEquiv K A B A' B' e
  have hy := (projectiveRescale_affineRingCoordinates u hA hB).2
  have hY' : zChartEquiv K A' B' (chartCoordinate K A' B' 2 1) = zChartAlgebraY A' B' :=
    zChartEquiv_coordinate_overRing K A' B' 1
  have hY : zChartEquiv K A B (chartCoordinate K A B 2 1) = zChartAlgebraY A B :=
    zChartEquiv_coordinate_overRing K A B 1
  change zChartEquiv K A B (r ((zChartEquiv K A' B').symm (zChartAlgebraY A' B'))) = _
  rw [← hY', RingEquiv.symm_apply_apply, hy, map_mul, zChartEquiv_ground, hY]

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
