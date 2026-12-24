import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianReverse

/-! A supported rotation and its isotopy relative to the two punctures on the inner side. -/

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

def taper (z : ℂ) : ℝ := min 1 (max 0 (4 * (1 - ‖z‖)))

theorem taper_one {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) : taper z = 1 :=
  min_eq_left (le_max_of_le_right (by linarith))

theorem taper_zero {z : ℂ} (hz : 1 ≤ ‖z‖) : taper z = 0 := by
  unfold taper
  rw [max_eq_left (by linarith),min_eq_right zero_le_one]

theorem taper_continuous : Continuous taper :=
  continuous_const.min (continuous_const.max
    (continuous_const.mul (continuous_const.sub continuous_norm)))

def spin (t : ℝ) (z : ℂ) := (circleParam (t * taper z) : ℂ) * z
def inner (t : ℝ) (z : ℂ) := (circleParam (t * (taper z - 1)) : ℂ) * z

theorem spin_continuous : Continuous fun p : ℝ × ℂ => spin p.1 p.2 :=
  (continuous_subtype_val.comp (continuous_circleParam.comp
    (continuous_fst.mul (taper_continuous.comp continuous_snd)))).mul continuous_snd

theorem inner_continuous : Continuous fun p : ℝ × ℂ => inner p.1 p.2 :=
  (continuous_subtype_val.comp (continuous_circleParam.comp
    (continuous_fst.mul ((taper_continuous.comp continuous_snd).sub continuous_const)))).mul
      continuous_snd

theorem spin_norm (t : ℝ) (z : ℂ) : ‖spin t z‖ = ‖z‖ := by
  rw [spin,norm_mul,Circle.norm_coe,one_mul]

theorem inner_norm (t : ℝ) (z : ℂ) : ‖inner t z‖ = ‖z‖ := by
  rw [inner,norm_mul,Circle.norm_coe,one_mul]

theorem spin_outer (t : ℝ) {z : ℂ} (hz : 1 ≤ ‖z‖) : spin t z = z := by
  simp [spin,taper_zero hz,circleParam]

theorem inner_fixed (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) : inner t z = z := by
  simp [inner,taper_one hz,circleParam]

theorem inner_end (z : ℂ) : inner 1 z = spin 1 z := by
  rw [inner,spin,one_mul,one_mul,param_period.sub_eq]

theorem inner_start (z : ℂ) : inner 0 z = z := by
  simp [inner,circleParam]

theorem spin_start (z : ℂ) : spin 0 z = z := by
  simp [spin,circleParam]

theorem spin_inv (t : ℝ) (z : ℂ) : spin (-t) (spin t z) = z := by
  have ht : taper (spin t z) = taper z := by rw [taper,spin_norm,taper]
  rw [spin,ht,neg_mul,spin]
  unfold circleParam
  rw [AddCircle.coe_neg,AddCircle.toCircle_neg,Circle.coe_inv]
  exact inv_mul_cancel_left₀ (Circle.coe_ne_zero _) _

def rotate (t : ℝ) : ℂ ≃ₜ ℂ where
  toFun := spin t
  invFun := spin (-t)
  left_inv := spin_inv t
  right_inv z := by simpa only [neg_neg] using spin_inv (-t) z
  continuous_toFun := spin_continuous.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := spin_continuous.comp (continuous_const.prodMk continuous_id)

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
