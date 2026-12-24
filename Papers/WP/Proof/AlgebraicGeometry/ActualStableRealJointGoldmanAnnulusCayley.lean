import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingDiskCharts
import Mathlib.Analysis.Complex.Schwarz

/-! Reading the hyperbolic displacement of a centered Cayley frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling.Developing

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel

local notation "SL₂" => SL(2, ℝ)
local notation "i₀" => UpperHalfPlane.I
local notation "Disk" => Metric.ball (0 : ℂ) 1
variable (S T : SL(2, ℝ)) (F₀ F : ℍ ≃ₜ ℍ) {b : ℍ}

open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Local.BorderedSource WP.V5.Spectral.ParabolicPairProof

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open scoped Real

theorem cayley_distance (z : ℍ) :
    ‖cayley z‖ ^ 2 * (Real.cosh (dist i₀ z) + 1) = Real.cosh (dist i₀ z) - 1 := by
  have h₁ : 0 < z.im := z.im_pos
  have h₂ : 0 < z.re ^ 2 + (z.im + 1) ^ 2 := by positivity
  rw [cayley, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, UpperHalfPlane.cosh_dist']
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, Complex.I_re, Complex.I_im,
    UpperHalfPlane.I_re, UpperHalfPlane.I_im, sub_zero, add_zero]
  field_simp
  ring

theorem cayley_mono {z w : ℍ} (h : ‖cayley z‖ ≤ ‖cayley w‖) :
    dist i₀ z ≤ dist i₀ w := by
  have hs := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) h 2)
    (show 0 ≤ Real.cosh (dist i₀ z) + 1 by positivity)
  rw [cayley_distance] at hs
  have hw : 0 < 1 - ‖cayley w‖ ^ 2 := by
    have hm := pow_lt_one₀ (norm_nonneg _) (cayley_norm_lt_one w) (by decide : (2 : ℕ) ≠ 0)
    exact sub_pos.mpr hm
  have hi : Real.cosh (dist i₀ z) ≤ Real.cosh (dist i₀ w) := by
    apply (mul_le_mul_iff_right₀ hw).mp
    linarith only [hs, cayley_distance w]
  simpa only [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.mp hi

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
