import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiResolvent

/-! The derivative ratios along a covering chart are bounded independently of the sheet. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal ContDiff Ring ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami


variable {G φ : ℂ → ℂ} {z : ℂ}

theorem plane_holomorphic (hg : DifferentiableAt ℂ G z) :
    dz G z = 2 * deriv G z ∧ dbar G z = 0 := by
  have he (v : ℂ) : fderiv ℝ G z v = v * deriv G z :=
    DFunLike.congr_fun (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv v
  unfold dz dbar
  rw [he, he, ← mul_assoc, Complex.I_mul_I]
  constructor <;> ring

theorem ratio_bound (hg : DifferentiableAt ℂ G z) (hgn : deriv G z ≠ 0)
    (hφ : DifferentiableAt ℝ φ (G z)) {C : ℝ} (hC : ‖fderiv ℝ φ (G z)‖ ≤ C) :
    ‖dz (φ ∘ G) z / dz G z‖ ≤ C ∧ ‖dbar (φ ∘ G) z / dz G z‖ ≤ C := by
  have he (v : ℂ) (hv : ‖v‖ = 1) :
      ‖fderiv ℝ (φ ∘ G) z v‖ ≤ C * ‖deriv G z‖ := by
    rw [fderiv_comp z hφ (hg.restrictScalars ℝ), ContinuousLinearMap.comp_apply]
    refine ((fderiv ℝ φ (G z)).le_opNorm _).trans ?_
    have hw : fderiv ℝ G z v = v * deriv G z :=
      DFunLike.congr_fun (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv v
    rw [hw, norm_mul, hv, one_mul]
    exact mul_le_mul_of_nonneg_right hC (norm_nonneg _)
  have hk := add_le_add (he 1 norm_one) (he Complex.I Complex.norm_I)
  have hn := norm_pos_iff.mpr hgn
  rw [(plane_holomorphic hg).1, norm_div, norm_div, norm_mul, Complex.norm_ofNat,
    div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    linarith
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    linarith

end WP.Analysis.PlanarRegularity.Beltrami
