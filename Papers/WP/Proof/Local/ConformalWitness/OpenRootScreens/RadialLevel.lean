import Papers.WP.Proof.Local.ConformalWitness.ChordScreen.ActualAlternatingPair
import Papers.WP.Proof.Geometry.AxisTubeCoordinates

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.OpenRootScreens

open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

/-- A literal coordinate of an original upper-half-plane point. This is
not logarithmic height: norm is the coordinate monotone on the cyclic chord. -/
def radialLevel (z : ℍ) : ℝ := Real.log ‖(z : ℂ)‖

theorem continuous_radialLevel : Continuous radialLevel :=
  (UpperHalfPlane.continuous_coe.norm).log (fun z => ne_of_gt (norm_coe_pos z))

/-- Original matrix dilation translates this exact coordinate on EVERY
actual point, without any on-axis condition. -/
theorem radialLevel_diagonal (L : ℝ) (z : ℍ) :
    radialLevel (diagonal L • z) = radialLevel z + L := by
  have hn : ‖((diagonal L • z : ℍ) : ℂ)‖ = Real.exp L * ‖(z : ℂ)‖ := by
    rw [diagonal_smul]
    change ‖(Real.exp L : ℂ) * (z : ℂ)‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos L)]
  rw [radialLevel, hn, Real.log_mul (Real.exp_ne_zero L) (ne_of_gt (norm_coe_pos z)), Real.log_exp]
  exact add_comm _ _

/-- The second ACTUAL Klein coordinate orders the same point norms. -/
theorem klein_im_lt_iff_norm_lt (z w : ℍ) :
    (klein z).im < (klein w).im ↔ ‖(z : ℂ)‖ < ‖(w : ℂ)‖ := by
  have hn (u : ℍ) : u.re ^ 2 + u.im ^ 2 = ‖(u : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm]
    simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, pow_two]
  have hk (u : ℍ) : (klein u).im = (‖(u : ℂ)‖ ^ 2 - 1) / (‖(u : ℂ)‖ ^ 2 + 1) := by
    dsimp only [klein, kleinDenom]
    rw [hn]
  rw [hk, hk, div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith)
  · intro h
    have hs := (sq_lt_sq₀ (norm_nonneg (z : ℂ)) (norm_nonneg (w : ℂ))).mpr h
    nlinarith

/-- Thus strict order in the original Klein parameter controls exact
cyclic radial phase, rather than a guessed monotonicity of hyperbolic height. -/
theorem klein_im_lt_iff_radialLevel_lt (z w : ℍ) :
    (klein z).im < (klein w).im ↔ radialLevel z < radialLevel w := by
  rw [radialLevel, radialLevel, Real.log_lt_log_iff (norm_coe_pos z) (norm_coe_pos w)]
  exact klein_im_lt_iff_norm_lt z w

end WP.V5.Local.ConformalWitness.OpenRootScreens
