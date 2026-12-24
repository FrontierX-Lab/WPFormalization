import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCotangentPowerChern
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCotangentMetric

/-! The actual two marked-conormal Chern connections in normalized coefficient charts. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

theorem fourthNormalizedCotangentConnection (z : ℂ) (v : Fin 1 → ℂ) :
    cotangentPowerConnection 2 z v =
      logarithmicConnection (fun w => weierstrassCotangentFrameWeight 1 w) z (v 0) := by
  have h : normalizedCotangentPowerFrameMetric 2 = (fun w => weierstrassCotangentFrameWeight 1 w) :=
    funext fun w => (weierstrassCotangentFrameWeight_fourthChart w).symm
  rw [cotangentPowerConnection_apply, h]

theorem sixthNormalizedCotangentConnection (z : ℂ) (v : Fin 1 → ℂ) :
    cotangentPowerConnection 3 z v =
      logarithmicConnection (fun w => weierstrassCotangentFrameWeight w 1) z (v 0) := by
  have h : normalizedCotangentPowerFrameMetric 3 = (fun w => weierstrassCotangentFrameWeight w 1) :=
    funext fun w => (weierstrassCotangentFrameWeight_sixthChart w).symm
  rw [cotangentPowerConnection_apply, h]

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
