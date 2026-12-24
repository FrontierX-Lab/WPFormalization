import Papers.WP.Proof.RandomGeometry.V5BCNative.AnalyticClosure.ActualBesselEndpoint
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualStationaryMass

/-! The literal vertical scales of the contour and label limits in
Budd–Curien Theorem 24 (43). -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC

/-- Budd–Curien's lifetime multiplier in their ordinary normalized
Brownian excursion limit. -/
def originalBCContourHeightScale : ℝ :=
  2 * |Real.cos WP.firstJ₀Zero| / WP.V5.Brownian.J1 WP.firstJ₀Zero

theorem originalBCContourHeightScale_pos : 0 < originalBCContourHeightScale := by
  unfold originalBCContourHeightScale
  exact div_pos
    (mul_pos (by norm_num) (abs_pos.mpr StationaryAnalytic.actual_cos_first_zero_neg.ne))
    (AnalyticClosure.actual_J1_pos_to_firstZero _ ⟨WP.firstJ0Zero_pos,le_rfl⟩)

theorem original_bc_contour_label_scale :
    4 * Real.pi / Real.sqrt (3 * WP.firstJ₀Zero) = 2 * WP.V5.Brownian.cWP := by
  unfold WP.V5.Brownian.cWP
  ring

end WP.V5.Brownian.BC
