import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiJump

/-! The inner and outer boundary integrals cancel in the limit. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

variable {f : ℂ → ℂ}

def boundary (f : ℂ → ℂ) (v : ℂ) (r θ : ℝ) := rad v θ • (r • f (ray r θ))

theorem boundary_continuous (h : ∀ z, ‖z‖ ≠ 1 → ContDiffAt ℝ 1 f z)
    (v : ℂ) {r : ℝ} (hr : 0 < r) (hr' : r ≠ 1) : Continuous (boundary f v r) := by
  have hc : Continuous (ray r) := (continuous_const (y := r)).smul continuous_unit
  exact (continuous_rad v).smul ((continuous_const (y := r)).smul
    (continuous_iff_continuousAt.mpr (fun θ =>
      (h (ray r θ) (by rw [ray_norm, abs_of_pos hr]; exact hr')).continuousAt.comp
        hc.continuousAt)))

theorem boundary_bound (v : ℂ) {r θ C : ℝ} (hr : 0 < r) (hr' : r ≤ 2)
    (h : ‖f (ray r θ)‖ ≤ C) : ‖boundary f v r θ‖ ≤ ‖v‖ * (2 * C) := by
  have hv : ‖rad v θ‖ ≤ ‖v‖ := by
    rw [Real.norm_eq_abs]
    exact (abs_re_le_norm _).trans (by rw [norm_mul, unit, norm_exp_ofReal_mul_I, mul_one])
  rw [boundary, norm_smul, norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_le_mul hv (mul_le_mul hr' h (norm_nonneg _) (by norm_num))
    (by positivity) (norm_nonneg _)

theorem collar : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 ∧ 1 < r⁻¹ ∧ r⁻¹ < 2 := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
    towards_one.eventually (gt_mem_nhds (one_lt_two : (1 : ℝ) < 2))] with r h h' h''
  exact ⟨h', h, (one_lt_inv₀ h').mpr h, h''⟩

theorem boundary_limit (h : ∀ z, ‖z‖ ≠ 1 → ContDiffAt ℝ 1 f z)
    (hf : Matches f) (v : ℂ) :
    Tendsto (fun r : ℝ => ∫ θ in Ioo (-π) π, boundary f v r θ - boundary f v r⁻¹ θ)
      (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hf.1
  let N := ‖v‖ * (2 * C)
  rw [← integral_zero (μ := (volume : Measure ℝ).restrict (Ioo (-π) π)) (G := ℂ)]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => N + N)
  · filter_upwards [collar] with r hr
    exact ((boundary_continuous h v hr.1 hr.2.1.ne).sub
      (boundary_continuous h v (inv_pos.mpr hr.1) hr.2.2.1.ne')).aestronglyMeasurable
  · filter_upwards [collar, hC] with r hr hc
    exact Eventually.of_forall fun θ => (norm_sub_le _ _).trans (add_le_add
      (boundary_bound v hr.1 (hr.2.1.trans one_lt_two).le (hc θ).1)
      (boundary_bound v (inv_pos.mpr hr.1) hr.2.2.2.le (hc θ).2))
  · exact integrableOn_const (measure_Ioo_lt_top.ne)
  · refine Eventually.of_forall fun θ => ?_
    simp only [boundary, ← smul_sub]
    simpa only [smul_zero] using!
      ((tendsto_const_nhds (x := rad v θ)).smul (hf.weighted θ))

end WP.Analysis.PlanarRegularity.Beltrami
