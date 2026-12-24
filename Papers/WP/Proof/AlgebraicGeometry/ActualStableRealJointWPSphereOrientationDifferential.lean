import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianSlope
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiJacobian

/-! The dominant complex direction of a real differential determines the local turn. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami

variable {f : ℂ → ℂ} {x y a : ℂ} {r : ℝ}

def mainPart (f : ℂ → ℂ) (x : ℂ) := dz f x / 2

def oppositePart (f : ℂ → ℂ) (x : ℂ) := dbar f x / 2

theorem differential_parts (f : ℂ → ℂ) (x z : ℂ) :
    fderiv ℝ f x z = z * mainPart f x + conj z * oppositePart f x := by
  let L := fderiv ℝ f x
  have h : L z = z.re * L 1 + z.im * L Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, ← Complex.real_smul, map_smul, Complex.real_smul]
    have he : L (z.re : ℂ) = z.re * L 1 := by
      rw [← Complex.real_smul, ← map_smul, Complex.real_smul, mul_one]
    rw [he]
  change L z = z * ((L 1 - Complex.I * L Complex.I) / 2) +
    conj z * ((L 1 + Complex.I * L Complex.I) / 2)
  rw [h]
  have hc : conj z = z.re - z.im * Complex.I := by
    apply Complex.ext <;> simp
  rw [hc]
  conv_rhs =>
    lhs
    lhs
    rw [← Complex.re_add_im z]
  linear_combination ((z.im : ℂ) * L Complex.I) * Complex.I_sq

theorem dominates_main (h : 0 < (fderiv ℝ f x).det) :
    ‖oppositePart f x‖ < ‖mainPart f x‖ := by
  unfold oppositePart mainPart
  rw [norm_div, norm_div]
  apply div_lt_div_of_pos_right _ (by norm_num)
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith only [h, jac f x])

theorem dominates_opposite (h : (fderiv ℝ f x).det < 0) :
    ‖mainPart f x‖ < ‖oppositePart f x‖ := by
  unfold oppositePart mainPart
  rw [norm_div, norm_div]
  apply div_lt_div_of_pos_right _ (by norm_num)
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith only [h, jac f x])

theorem near_part (h : DifferentiableAt ℝ f x) {A B : ℂ → ℂ} {p q : ℝ}
    (hd : ∀ z, fderiv ℝ f x z = A z + B z)
    (ha : ∀ z, ‖A z‖ = ‖z‖ * p) (hb : ∀ z, ‖B z‖ = ‖z‖ * q) (hqp : q < p) :
    ∃ U ∈ 𝓝 x, ∀ w ∈ U, w ≠ x → ‖f w - f x - A (w - x)‖ < ‖A (w - x)‖ := by
  have ht := h.hasFDerivAt.isLittleO.def (half_pos (sub_pos.mpr hqp))
  refine ⟨_, ht, ?_⟩
  intro w hw hw'
  change ‖f w - f x - fderiv ℝ f x (w - x)‖ ≤ _ * ‖w - x‖ at hw
  rw [hd, ← sub_sub] at hw
  apply lt_of_le_of_lt (norm_le_norm_sub_add _ (B (w - x)))
  rw [ha, hb]
  linarith only [hw, mul_lt_mul_of_pos_left hqp (norm_pos_iff.mpr (sub_ne_zero.mpr hw'))]

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
