import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusPick

/-! Explicit periodic upper half-plane parameter of a round annulus. -/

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

open Function.Periodic

def annulusPeriod (r R : ℝ) : ℝ := 2 * π ^ 2 / Real.log (R / r)

def annulusMap (r R : ℝ) (z : ℍ) : ℂ :=
  R * qParam (annulusPeriod r R) (Complex.log (z : ℂ))

variable {r R : ℝ}

theorem annulus_positive (hr : 0 < r) (hR : r < R) : 0 < annulusPeriod r R :=
  div_pos (by positivity) (Real.log_pos ((one_lt_div hr).mpr hR))

theorem annulus_range (hr : 0 < r) (hR : r < R) (z : ℍ) :
    r < ‖annulusMap r R z‖ ∧ ‖annulusMap r R z‖ < R := by
  have h := annulus_positive hr hR
  have hp := hr.trans hR
  have hz : 0 < (Complex.log (z : ℂ)).im := by
    rw [Complex.log_im]
    exact lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr z.im_pos.le)
      (fun he => z.im_pos.ne' (Complex.arg_eq_zero_iff.mp he.symm).2)
  have ht : (Complex.log (z : ℂ)).im < π := by
    rw [Complex.log_im]
    exact Complex.arg_lt_pi_iff.mpr (Or.inr z.im_ne_zero)
  rw [annulusMap, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  refine ⟨?_, mul_lt_of_lt_one_right hp (norm_qParam_lt_one h hz)⟩
  have hw : r = R * Real.exp (-2 * π * π / annulusPeriod r R) := by
    have ha : -2 * π * π / annulusPeriod r R = -Real.log (R / r) := by
      unfold annulusPeriod
      rw [div_div_eq_mul_div]
      field_simp
    rw [ha, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  apply hw.trans_lt
  rw [norm_qParam]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
    (div_lt_div_of_pos_right (mul_lt_mul_of_neg_left ht (by linarith [Real.pi_pos])) h)) hp

theorem annulus_smooth (r R : ℝ) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (annulusMap r R) := by
  intro z
  have hg : ContDiffAt ℂ ∞
      (fun w : ℂ => (R : ℂ) * qParam (annulusPeriod r R) (Complex.log w)) (z : ℂ) :=
    contDiffAt_const.mul ((contDiff_qParam (h := annulusPeriod r R) _).contDiffAt.comp _
      (Complex.contDiffAt_log z.mem_slitPlane))
  exact hg.contMDiffAt.comp z (UpperHalfPlane.contMDiff_coe z)

theorem annulus_period (hr : 0 < r) (hR : r < R) (z : ℍ) :
    annulusMap r R (diagonal (annulusPeriod r R) • z) = annulusMap r R z := by
  let a := annulusPeriod r R
  have ha : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (annulus_positive hr hR).ne'
  have hx : (z : ℂ) ≠ 0 := fun hz => z.im_ne_zero (congrArg Complex.im hz)
  have hg : ((diagonal a • z : ℍ) : ℂ) = (Real.exp a : ℂ) * z := by
    rw [diagonal_smul, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
  unfold annulusMap
  rw [hg, Complex.log_ofReal_mul (Real.exp_pos a) hx,
    Real.log_exp, qParam, qParam, mul_add, add_div, mul_div_cancel_right₀ _ ha,
    Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
