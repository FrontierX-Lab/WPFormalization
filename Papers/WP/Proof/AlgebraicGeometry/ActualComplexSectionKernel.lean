import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionRegularForm

/-! A compact smooth representative of the signed order at a point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open InnerProductSpace
open WP.Geometry.Cohomology ContinuousAlternatingMap MeasureTheory Filter Set Metric
open scoped Real Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.Radial


variable {R : ℝ} {u : ℂ → ℂ} {m : ℤ} {a : ℂ → ComplexOne} {z : ℂ}


theorem regular_curl (hR : 0 < R) (m : ℤ) (ha : ContDiffAt ℝ ∞ a z)
    (hu : ContDiffAt ℝ ∞ u z) (hv : u z ≠ 0) :
    extDeriv (regular R m u a) z ![1,Complex.I] =
      realLineChernForm a z ![1,Complex.I] - (m : ℝ) * kernel (cutoff hR) z := by
  have h₁ := ha.differentiableAt (by simp)
  have h₂ := (contDiffAt_complexLineGaugeForm hu hv).differentiableAt (by simp)
  have h₃ : DifferentiableAt ℝ (localForm R) z :=
    (dc_smooth J ((trunc_smooth hR).comp
      (contDiff_id.norm_sq ℝ)).contDiffAt).differentiableAt (by simp)
  have hn := normalize.differentiableAt.comp z (h₁.add h₂)
  have he : regular R m u a = normalize ∘ (a + complexLineGaugeForm u) +
      (m : ℝ) • localForm R := rfl
  have H : extDeriv (normalize ∘ (a + complexLineGaugeForm u)) z = realLineChernForm a z := by
    have h := extDeriv_compContinuousAlternatingMap realChernCoefficient
      (a + complexLineGaugeForm u) (h₁.add h₂)
    rw [extDeriv_add h₁ h₂,extDeriv_complexLineGaugeForm_eq_zero u (hu.of_le (by simp)) hv,
      add_zero] at h
    exact h
  rw [he,extDeriv_add hn (h₃.const_smul _),H,extDeriv_smul,← zeroForm_coeff hR,
    zeroForm,ContinuousAlternatingMap.neg_apply,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul,mul_neg,sub_neg_eq_add]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.Radial
