import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalDirectEtaleNodeComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleDifferentialMapDetection

/-! The actual original affine canonical line agrees with the regular
differential on the entire chosen normalized étale branch. -/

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
private abbrev W (right : Bool) := actualEtaleNodePolynomialBranchRing K T right
private abbrev M (right : Bool) := actualEtaleNodeBranchDifferentials K T right

/-- The genuine differential map from the actual original étale node
chart to its chosen actual normalized smooth branch. -/
def actualNormalizedNodeBranchDifferentialMap (right : Bool) :
    letI := actualEtaleNodeGroundAlgebra K T
    letI := actualEtaleNodeBranchChartAlgebra K T right
    letI := actualEtaleNodeBranchGroundAlgebra K T right
    letI := actualEtaleNodeBranchOverGround K T right
    Ω[T⁄K] →ₗ[T] M K T right := by
  letI := actualEtaleNodeGroundAlgebra K T
  letI := actualEtaleNodeBranchChartAlgebra K T right
  letI := actualEtaleNodeBranchGroundAlgebra K T right
  letI := actualEtaleNodeBranchOverGround K T right
  exact ((D K (W K T right)).compAlgebraMap T).liftKaehlerDifferential

variable {A : Type} [CommRing A] [Algebra K A] [Algebra A T] [Algebra.Etale A T]

set_option maxRecDepth 2500 in
set_option maxHeartbeats 2000000 in
-- Both actual line maps agree on the true node coordinate derivations and thus on all genuine differentials.
/-- The canonical comparison on the true normalized branch carries
the entire original affine canonical differential to the actual
regular branch differential included into the genuine conductor Hom. -/
theorem actualAffineCanonicalOnOriginalNormalizedNodeBranch_fundamental
    (hTower : letI := actualEtaleNodeGroundAlgebra K T; IsScalarTower K A T)
    (L : ActualRelativeAffineCanonicalLine K A) (right : Bool)
    (ω : letI := actualEtaleNodeGroundAlgebra K T; Ω[T⁄K]) :
    letI := actualEtaleNodeGroundAlgebra K T
    letI := actualEtaleNodeBranchChartAlgebra K T right
    letI := actualEtaleNodePolynomialBranchAlgebra K T right
    letI := actualEtaleNodeBranchGroundAlgebra K T right
    letI := hTower
    actualAffineCanonicalOnOriginalNormalizedNodeBranch K T hTower L right
      ((1 : W K T right) ⊗ₜ[T] L.extensionFundamental (T := T) ω)
      (actualEtaleNodeBranchConductorGenerator K T right) =
        algebraMap (Polynomial K) (W K T right) Polynomial.X •
          actualNormalizedNodeBranchDifferentialMap K T right ω := by
  let _ := actualEtaleNodeGroundAlgebra K T
  let _ := actualEtaleNodeZeroAdjunctionAlgebra K T
  let _ := actualEtaleNodeGround_tower K T
  let _ := actualEtaleNodeZeroAdjunction_etale K T
  let _ := actualUniversalNodeNativeAdjunctionModule K (0 : K)
  let _ := actualEtaleNodeBranchChartAlgebra K T right
  let _ := actualEtaleNodePolynomialBranchAlgebra K T right
  let _ := actualEtaleNodeBranchGroundAlgebra K T right
  let _ := actualEtaleNodeBranchOverGround K T right
  let _ := hTower
  let B := W K T right
  let N := M K T right
  let I := actualEtaleNodeBranchConductor K T right
  have smul_eq (t : T) (x : N) : t • x = (algebraMap T B t) • x :=
    (algebraMap_smul B t x).symm
  let C := actualAffineCanonicalOnOriginalNormalizedNodeBranch K T hTower L right
  let μ := L.extensionFundamental (T := T)
  let w : (I →ₗ[B] N) →ₗ[B] N :=
    LinearMap.applyₗ (R := B) (actualEtaleNodeBranchConductorGenerator K T right)
  let i₀ : (T ⊗[A] L.coefficientModule) →ₗ[T] B ⊗[T] (T ⊗[A] L.coefficientModule) :=
    TensorProduct.mk _ _ _ (1 : B)
  let H : (B ⊗[T] (T ⊗[A] L.coefficientModule)) →ₗ[T] N :=
    { toFun := w.comp C.toLinearMap
      map_add' := (w.comp C.toLinearMap).map_add
      map_smul' := fun t x ↦ by
        change w (C (t • x)) = t • w (C x)
        rw [smul_eq, ← w.map_smul, ← C.map_smul]
        congr 2
        exact (algebraMap_smul B t x).symm }
  let F : Ω[T⁄K] →ₗ[T] N := (H.comp i₀).comp μ
  let coord : N →ₗ[B] N := algebraMap (Polynomial K) B Polynomial.X • LinearMap.id
  let G : Ω[T⁄K] →ₗ[T] N :=
    (coord.restrictScalars T).comp (actualNormalizedNodeBranchDifferentialMap K T right)
  have hFG : F = G := by
    apply actualEtaleDifferentialMap_eq_of_ground_D (A := R K)
    intro a
    let η := actualAffineCanonicalDirectEtaleNodeComparison K T hTower L
    let β := actualEtaleNodeAdjunction_toOriginalNormalizedConductorLine K T right
    let d := D K T (algebraMap (R K) T a)
    let x := algebraMap (Polynomial K) B Polynomial.X
    change β ((AlgebraTensorModule.congr (LinearEquiv.refl B B) η)
        ((1 : B) ⊗ₜ[T] μ d)) (actualEtaleNodeBranchConductorGenerator K T right) =
      x • actualNormalizedNodeBranchDifferentialMap K T right d
    rw [AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]
    have hEta := actualAffineCanonicalDirectEtaleNodeComparison_D K T hTower L a
    change η (μ d) = (1 : T) ⊗ₜ[R K] actualNodeFundamentalDifferential K 0 (D K (R K) a) at hEta
    rw [hEta, actualNormalizedNodeBranchDifferentialMap, Derivation.liftKaehlerDifferential_comp_D]
    have hBranch := actualEtaleNodeAdjunction_toOriginalNormalizedConductorLine_D K T right a
    rw [actualEtaleNodeFundamentalDifferential_D] at hBranch
    exact hBranch
  exact DFunLike.congr_fun hFG ω

end WP.AlgebraicGeometry.MarkedCurves
