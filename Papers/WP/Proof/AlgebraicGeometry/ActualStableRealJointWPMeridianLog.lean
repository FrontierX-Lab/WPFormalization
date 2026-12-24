import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianAngle

/-! A conformal logarithmic coordinate recording angle and inward radial orientation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

open WP.Topology.PlanarJordanBridge
open scoped Real

def flatten (w z : ℂ) := Complex.log (z/w) * (-Complex.I)

theorem flatten_im {w : ℂ} (hw : ‖w‖ = 1) (z : ℂ) :
    (flatten w z).im = -Real.log ‖z‖ := by
  simp [flatten,Complex.mul_im,Complex.log_re,hw]

theorem flatten_at {w : ℂ} (hw : w ≠ 0) : flatten w w = 0 := by
  simp [flatten,hw]

theorem flatten_near {w : ℂ} (hw : w ≠ 0) (a : ℝ) (ha : |a| < 1 / 2) :
    (flatten w ((circleParam a : ℂ) * w)).re = 2*π*a := by
  have hn := abs_lt.mp ha
  have hu : -(π) < (((2*π*a : ℝ) : ℂ) * Complex.I).im := by
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,
      Complex.I_re,zero_mul,add_zero]
    nlinarith [Real.pi_pos]
  have hl : (((2*π*a : ℝ) : ℂ) * Complex.I).im ≤ π := by
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,
      Complex.I_re,zero_mul,add_zero]
    nlinarith [Real.pi_pos]
  unfold flatten circleParam
  rw [mul_div_cancel_right₀ _ hw,AddCircle.toCircle_apply_mk,div_one,Circle.coe_exp,
    Complex.log_exp hu hl]
  simp [Complex.mul_re,Complex.mul_im]

theorem positive_flatten {g : ℂ → ℂ} (hg : positive g) (hc : ContinuousAt g 0)
    (hw : g 0 ≠ 0) : positive (flatten (g 0) ∘ g) := by
  let w := g 0
  have hp : w / w ∈ Complex.slitPlane := by rw [div_self hw]; exact Complex.one_mem_slitPlane
  have he : HasDerivAt (flatten w) ((w/w)⁻¹ * (1/w) * (-Complex.I)) w :=
    ((Complex.hasDerivAt_log hp).comp (h := fun z => z / w) w
      ((hasDerivAt_id' w).div_const w)).mul_const _
  refine positive_change hg hc he (by dsimp [w]; simp [hw]) ?_
  have ht : Continuous (fun z : ℂ => z/w) := continuous_id.div_const _
  filter_upwards [ht.continuousAt.preimage_mem_nhds
    (Complex.isOpen_slitPlane.mem_nhds hp)] with z hz
  exact ((Complex.differentiableAt_log hz).continuousAt.comp
    (f := fun v => v / w) ht.continuousAt).mul continuousAt_const

theorem angle_ratio (x y : ℝ) :
    (circleParam x : ℂ) = (circleParam (x-y) : ℂ) * (circleParam y : ℂ) := by
  have h : (circleParam (x-y) : Circle) * (circleParam y : Circle) = (circleParam x : Circle) := by
    unfold circleParam
    rw [←AddCircle.toCircle_add,← AddCircle.coe_add,sub_add_cancel]
  exact (congrArg (fun z : Circle => (z:ℂ)) h).symm

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
