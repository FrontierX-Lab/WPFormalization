import Papers.WP.Proof.Geometry.ActualFourMarkedCanonicalZChart
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodeDifferentialScalarChange

/-! The true canonical fundamental differential on the original relative
node chart reads both original normalized coordinates. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open KaehlerDifferential WP.AlgebraicGeometry.UniversalSmoothing
open WP.Geometry.ConicNativeExt WP.Geometry.OriginalMarkedCartier

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

/-- In the actual ordered node frame, the fundamental differential
has coefficients `x` on `dx` and `-y` on `dy` with the original ground action. -/
theorem markedZCanonicalNodeDifferential_ordered (i : Fin 2) :
    letI := (zGround K).toAlgebra
    actualAffineNodeDifferentialFrame (markedZCanonicalNodeChart K)
      (D (markedBaseRing K) (markedZRing K) (zCoordinate K i)) =
        ![zCoordinate K 0, -zCoordinate K 1] i := by
  let := (zGround K).toAlgebra
  let c := markedZCanonicalNodeChart K
  have h (j : Fin 2) : c.coordinate (actualNodeOrderedCoordinate (markedBaseRing K) c.smoothing j) =
      zCoordinate K j := by
    fin_cases j
    · change c.coordinate (actualNodeOrderedCoordinate (markedBaseRing K) c.smoothing 0) =
        zCoordinate K 0
      rw [actualNodeOrderedCoordinate_zero]
      exact markedZCanonicalCoordinateIso_inner K
    · change c.coordinate (actualNodeOrderedCoordinate (markedBaseRing K) c.smoothing 1) =
        zCoordinate K 1
      rw [actualNodeOrderedCoordinate_one]
      exact markedZCanonicalCoordinateIso_outer K
  simpa only [h] using actualAffineNodeDifferentialFrame_ordered c i

end WP.Geometry.GlobalConormal
