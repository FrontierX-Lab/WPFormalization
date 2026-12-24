import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeWave

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)

theorem phase_offset {z a b : ℂ} {B t : ℝ}
    (hn : z ≠ 0) (he : Complex.exp b = unitPhase z B / wave t) :
    unitPhase z (B + (a - b).im / (2 * Real.pi)) =
      unitPhase (Complex.exp a) 0 * wave t := by
  have hv : Complex.exp (b + (t : ℂ) * Ω) = unitPhase z B := by
    rw [Complex.exp_add, he]
    exact div_mul_cancel₀ _ (wave_ne t)
  have hh : (a - b).im / (2 * Real.pi) =
      0 + t - (b + (t : ℂ) * Ω - a).im / (2 * Real.pi) := by
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat]
    field_simp
    ring
  have hh' := unitPhase_shift (u := a) rfl hv hh
  rw [wave, ← hh']
  conv_rhs => rw [unitPhase, norm_unitPhase hn, Complex.ofReal_one, div_one]
  rw [unitPhase, unitPhase, Complex.ofReal_add, add_mul, Complex.exp_add]
  exact (mul_assoc _ _ _).symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
