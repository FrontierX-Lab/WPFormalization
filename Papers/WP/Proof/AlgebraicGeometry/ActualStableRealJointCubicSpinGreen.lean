import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinPrimitive
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspSubGreen

/-! Stokes for compactly supported complex primitives in fibre coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter
open scoped Topology ContDiff ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville

local notation "D₀" => mirror ((1, Complex.I) : ℂ × ℂ)


namespace Puncture
open MeasureTheory Set Metric
open scoped Real

theorem spin_direction {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (v : ℂ) : Integrable (rd v f) ∧ (∫ z, rd v f z) = 0 := by
  have hh : ContDiff ℝ ∞ (rd v f) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hi : Integrable (rd v f) :=
    hh.continuous.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : ℂ => (1 : ℂ)) (g := f) (v := v) (μ := volume)
    (by simp) (by simp only [one_mul]; exact hi)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun z _ => hf.differentiable (by simp) z)
  exact ⟨hi, by simpa [rd] using h⟩

theorem spin_green {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (dz (D₀) f) ∧ (∫ z, dz (D₀) f z) = 0 := by
  obtain ⟨h₁,e₁⟩ := spin_direction hf hc 1
  obtain ⟨h₂,e₂⟩ := spin_direction hf hc (-Complex.I)
  have ha := h₁.const_mul ((2 : ℂ)⁻¹)
  have hb := h₂.const_mul (Complex.I / 2)
  refine ⟨ha.sub hb, ?_⟩
  simp only [dz,mirror,integral_sub ha hb,integral_const_mul,e₁,e₂,mul_zero,sub_zero]

end Puncture
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville
