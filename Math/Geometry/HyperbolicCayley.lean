import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.Complex.UnitDisc.Basic
import Mathlib.Tactic

noncomputable section
open scoped UpperHalfPlane
open Complex Set

namespace WP.Geometry.HyperbolicBoundary

/-- The actual Cayley fractional-linear map on the upper half plane. -/
def cayley (z : ℍ) : ℂ := ((z : ℂ) - I) / ((z : ℂ) + I)

theorem cayley_denominator_ne_zero (z : ℍ) : (z : ℂ) + I ≠ 0 := by
  intro h
  have he := congrArg Complex.im h
  simp only [Complex.add_im, UpperHalfPlane.coe_im, Complex.I_im, Complex.zero_im] at he
  linarith only [z.im_pos, he]

theorem cayley_norm_lt_one (z : ℍ) : ‖cayley z‖ < 1 := by
  rw [cayley, norm_div, div_lt_one (norm_pos_iff.mpr (cayley_denominator_ne_zero z))]
  have hsq : Complex.normSq ((z : ℂ) - I) < Complex.normSq ((z : ℂ) + I) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sub_zero, add_zero]
    nlinarith only [z.im_pos]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq
  nlinarith only [hsq, norm_nonneg ((z : ℂ) - I), norm_nonneg ((z : ℂ) + I)]

theorem continuous_cayley : Continuous cayley :=
  (UpperHalfPlane.continuous_coe.sub continuous_const).div
    (UpperHalfPlane.continuous_coe.add continuous_const) cayley_denominator_ne_zero

/-- Explicit inverse fractional-linear formula, prior to restricting to the disc. -/
def inverseCayley (w : ℂ) : ℂ := I * (1 + w) / (1 - w)

theorem one_sub_ne_zero_of_norm_lt_one (w : ℂ) (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  have he : w = 1 := (sub_eq_zero.mp h).symm
  simp only [he, norm_one, lt_self_iff_false] at hw

theorem inverseCayley_im (w : ℂ) :
    (inverseCayley w).im = (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
  simp only [inverseCayley, Complex.div_im, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
    Complex.normSq_apply]
  ring

theorem inverseCayley_im_pos (w : ℂ) (hw : ‖w‖ < 1) : 0 < (inverseCayley w).im := by
  rw [inverseCayley_im]
  apply div_pos
  · rw [Complex.normSq_eq_norm_sq]
    nlinarith only [hw, norm_nonneg w]
  · exact Complex.normSq_pos.mpr (one_sub_ne_zero_of_norm_lt_one w hw)

/-- The actual upper-half-plane to open-unit-disc homeomorphism. -/
def cayleyHomeomorph : ℍ ≃ₜ Metric.ball (0 : ℂ) 1 where
  toFun z := ⟨cayley z, by simpa only [Metric.mem_ball, dist_zero_right] using cayley_norm_lt_one z⟩
  invFun w := ⟨inverseCayley w, inverseCayley_im_pos w
    (by simpa only [Metric.mem_ball, dist_zero_right] using w.property)⟩
  left_inv z := by
    apply UpperHalfPlane.ext
    change inverseCayley (cayley z) = (z : ℂ)
    unfold inverseCayley cayley
    field_simp [cayley_denominator_ne_zero z]
    ring
  right_inv w := by
    apply Subtype.ext
    change cayley ⟨inverseCayley w, _⟩ = (w : ℂ)
    have hn : (1 : ℂ) - (w : ℂ) ≠ 0 := one_sub_ne_zero_of_norm_lt_one w
      (by simpa only [Metric.mem_ball, dist_zero_right] using w.property)
    unfold cayley inverseCayley
    field_simp [hn]
    ring
  continuous_toFun := continuous_cayley.subtype_mk (fun z =>
    by simpa only [Metric.mem_ball, dist_zero_right] using cayley_norm_lt_one z)
  continuous_invFun := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    exact (continuous_const.mul (continuous_const.add continuous_subtype_val)).div
      (continuous_const.sub continuous_subtype_val)
      (fun w => one_sub_ne_zero_of_norm_lt_one w
        (by simpa only [Metric.mem_ball, dist_zero_right] using w.property))

end WP.Geometry.HyperbolicBoundary
