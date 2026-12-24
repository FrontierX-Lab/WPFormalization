import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassFiniteChartIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassFieldIntegral

/-! The actual short Weierstrass cubic is integral over every coefficient field. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

/-- The original standard affine chart is a domain, and the original `Y*Z` overlap
transfers integrality to the marked chart and the full short cubic. -/
theorem projectiveCurve_isIntegral (K : Type) [Field K] (A B : K) :
    IsIntegral (projectiveCurve K A B) := by
  let : IsDomain (zChartAlgebra A B) := zChartAlgebra_isDomain K A B
  let e := zChartEquiv K A B
  let : IsDomain (chartRing K A B 2) := Function.Injective.isDomain e.toRingHom e.injective
  exact projectiveCurve_isIntegral_of_zChart K A B

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
