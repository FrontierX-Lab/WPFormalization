import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodalCanonicalNativeFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNormalizedAdjunction

/-! An arbitrary original affine canonical presentation has a literal
comparison to the true native line on its genuine étale node chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K T : Type) [Field K] [CommRing T] [Algebra (CoordinateRing K) T]
  [Algebra.Etale (CoordinateRing K) T]

private abbrev R := NodeTensor.CoordinateRing K (0 : K)
private abbrev E := actualUniversalNodeNativeAdjunction K (0 : K)

private def actualChartMaps :
    letI := actualEtaleNodeGroundAlgebra K T
    ActualAffineRelativeNodeChartMaps K K T := by
  letI := actualEtaleNodeGroundAlgebra K T
  letI := actualEtaleNodeZeroAdjunctionAlgebra K T
  letI := actualEtaleNodeGround_tower K T
  letI := actualEtaleNodeZeroAdjunction_etale K T
  refine
    { smoothing := 0
      coefficient := RingHom.id K
      coordinate := algebraMap (R K) T
      coefficient_etale := RingHom.Etale.of_bijective Function.bijective_id
      coordinate_etale := RingHom.etale_algebraMap.mpr inferInstance
      ground_eq := ?_ }
  rw [RingHom.comp_id]
  exact (IsScalarTower.algebraMap_eq K (R K) T).symm

variable {A : Type} [CommRing A] [Algebra K A] [Algebra A T] [Algebra.Etale A T]

set_option maxRecDepth 2500 in
set_option maxHeartbeats 1600000 in
-- Compare both actual presentations on the genuine common étale ring before taking its native frame.
/-- The actual original affine line extends to the genuine normalized
node source's actual native adjunction module on the original étale chart. -/
def actualAffineCanonicalDirectEtaleNodeComparison
    (hTower : letI := actualEtaleNodeGroundAlgebra K T; IsScalarTower K A T)
    (L : ActualRelativeAffineCanonicalLine K A) :
    letI := actualEtaleNodeZeroAdjunctionAlgebra K T
    letI := actualUniversalNodeNativeAdjunctionModule K (0 : K)
    T ⊗[A] L.coefficientModule ≃ₗ[T] T ⊗[R K] E K := by
  letI := actualEtaleNodeGroundAlgebra K T
  letI := actualEtaleNodeZeroAdjunctionAlgebra K T
  letI := actualUniversalNodeNativeAdjunctionModule K (0 : K)
  letI := hTower
  let c := actualChartMaps K T
  let M : ActualRelativeAffineCanonicalLine K T := .nodal K T c
  exact (L.extensionCompare (T := T) M).val ≪≫ₗ
    actualAffineNodalCanonicalNativeFrame (A := T) c ≪≫ₗ actualEtaleNodeAdjunctionFrame K 0 T

set_option maxRecDepth 2500 in
set_option maxHeartbeats 1800000 in
-- The original comparison intertwines the actual affine canonical differential and native coefficient.
/-- On every genuine étale differential, the original canonical
comparison is the actual grounded node differential read in its
original native adjunction frame. -/
theorem actualAffineCanonicalDirectEtaleNodeComparison_fundamental
    (hTower : letI := actualEtaleNodeGroundAlgebra K T; IsScalarTower K A T)
    (L : ActualRelativeAffineCanonicalLine K A)
    (ω : letI := actualEtaleNodeGroundAlgebra K T; Ω[T⁄K]) :
    letI := actualEtaleNodeGroundAlgebra K T
    letI := actualEtaleNodeZeroAdjunctionAlgebra K T
    letI := actualUniversalNodeNativeAdjunctionModule K (0 : K)
    letI := hTower
    actualAffineCanonicalDirectEtaleNodeComparison K T hTower L
      (L.extensionFundamental (T := T) ω) =
        actualEtaleNodeAdjunctionFrame K 0 T
          (actualAffineNodeDifferentialFrame (actualChartMaps K T) ω) := by
  let _ := actualEtaleNodeGroundAlgebra K T
  let _ := actualEtaleNodeZeroAdjunctionAlgebra K T
  let _ := actualUniversalNodeNativeAdjunctionModule K (0 : K)
  let _ := hTower
  let c := actualChartMaps K T
  let M : ActualRelativeAffineCanonicalLine K T := .nodal K T c
  let a := L.extensionCompare (T := T) M
  let E := actualEtaleNodeAdjunctionFrame K 0 T
  have ha : a.val (L.extensionFundamental (T := T) ω) =
      M.extensionFundamental (T := T) ω := DFunLike.congr_fun a.property ω
  change E (actualAffineNodalCanonicalNativeFrame (A := T) c
    (a.val (L.extensionFundamental (T := T) ω))) = _
  rw [ha, actualAffineNodalCanonicalNativeFrame_fundamental (A := T) c ω]

/-- The arbitrary original affine canonical module pulled through the
actual node chart to its genuine normalized branch is the Hom
from the original conductor into the original regular differentials. -/
def actualAffineCanonicalOnOriginalNormalizedNodeBranch
    (hTower : letI := actualEtaleNodeGroundAlgebra K T; IsScalarTower K A T)
    (L : ActualRelativeAffineCanonicalLine K A) (right : Bool) :
    let W := actualEtaleNodePolynomialBranchRing K T right
    letI := actualEtaleNodeBranchChartAlgebra K T right
    W ⊗[T] (T ⊗[A] L.coefficientModule) ≃ₗ[W]
      (actualEtaleNodeBranchConductor K T right →ₗ[W]
        actualEtaleNodeBranchDifferentials K T right) := by
  let W := actualEtaleNodePolynomialBranchRing K T right
  letI := actualEtaleNodeBranchChartAlgebra K T right
  exact AlgebraTensorModule.congr (LinearEquiv.refl W W)
    (actualAffineCanonicalDirectEtaleNodeComparison K T hTower L) ≪≫ₗ
    actualEtaleNodeAdjunction_toOriginalNormalizedConductorLine K T right

set_option maxRecDepth 2500 in
set_option maxHeartbeats 1900000 in
-- Read the grounded differential in the actual literal zero-parameter coordinate algebra.
/-- The original affine canonical presentation restricts to exactly the
native adjunction differential on each original input coordinate. -/
theorem actualAffineCanonicalDirectEtaleNodeComparison_D
    (hTower : letI := actualEtaleNodeGroundAlgebra K T; IsScalarTower K A T)
    (L : ActualRelativeAffineCanonicalLine K A) (a : R K) :
    letI := actualEtaleNodeGroundAlgebra K T
    letI := actualEtaleNodeZeroAdjunctionAlgebra K T
    letI := actualUniversalNodeNativeAdjunctionModule K (0 : K)
    letI := hTower
    actualAffineCanonicalDirectEtaleNodeComparison K T hTower L
      (L.extensionFundamental (T := T) (D K T (algebraMap (R K) T a))) =
      (1 : T) ⊗ₜ[R K] actualNodeFundamentalDifferential K 0 (D K (R K) a) := by
  let _ := actualEtaleNodeGroundAlgebra K T
  let _ := actualEtaleNodeZeroAdjunctionAlgebra K T
  let _ := actualUniversalNodeNativeAdjunctionModule K (0 : K)
  let _ := hTower
  let c := actualChartMaps K T
  rw [actualAffineCanonicalDirectEtaleNodeComparison_fundamental K T hTower L]
  let C := (actualChartMaps K T).coefficient.toAlgebra
  let B := (c.coordinate.comp (algebraMap K (R K))).toAlgebra
  let _ : Algebra K K := C
  let _ : Algebra K T := B
  let _ : IsScalarTower K K T := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsScalarTower K (R K) T := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra.Etale (R K) T := actualEtaleNodeZeroAdjunction_etale K T
  change actualEtaleNodeAdjunctionFrame K 0 T ((actualEtaleNodeAdjunctionFrame K 0 T).symm
    (actualEtaleNodeGroundFundamentalDifferential K K T 0 (D K T (algebraMap (R K) T a)))) = _
  rw [LinearEquiv.apply_symm_apply, actualEtaleNodeGroundFundamentalDifferential_D]

end WP.AlgebraicGeometry.MarkedCurves
