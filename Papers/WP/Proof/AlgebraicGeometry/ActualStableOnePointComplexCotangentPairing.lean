import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointComplexCoarseCurvature
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassRealCotangentClass
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedAutomorphismComparison

/-! The compactified complex one-pointed pairing uses the original marked automorphisms. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open WP.Geometry.ProjectiveRealCohomology WP.Geometry.ProjectiveCohomologyComputation

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective

/-- The real compact pairing in the complex coarse coordinates with the original generic
automorphism weight. -/
def complexStableOnePointOrbifoldPairing : RealProjectiveCohomology →ₗ[ℝ] ℝ :=
  ((Nat.card (MarkedCubicIso ℂ 1 1 1 1) : ℝ)⁻¹) • realTotalPairing

/-- The fixed-family pairing uses the exact Chern mass from its actual coefficient charts. -/
theorem complexStableOnePointCotangentPairing_eq_curvatureIntegral :
    complexStableOnePointOrbifoldPairing markedShortCotangentClass =
      (complexStableOnePointCurvatureMeasure univ).toReal := by
  rw [complexStableOnePointOrbifoldPairing, LinearMap.smul_apply,
    markedShortCotangentClass_ordinaryPairing,
    complexMarkedCubicAutomorphisms_card one_ne_zero one_ne_zero,
    complexStableOnePointCurvatureMeasure_total]
  norm_num [smul_eq_mul]

theorem complexStableOnePointCotangentPairing :
    complexStableOnePointOrbifoldPairing markedShortCotangentClass = 1 / 24 :=
  complexStableOnePointCotangentPairing_eq_curvatureIntegral.trans
    complexStableOnePointCurvatureMeasure_total

end WP.AlgebraicGeometry.MarkedCurves
