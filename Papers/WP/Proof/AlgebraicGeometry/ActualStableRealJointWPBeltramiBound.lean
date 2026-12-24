import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiPullback

/-! Essentially bounded derivatives in the original disk parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal ContDiff Ring ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami


variable {G φ : ℂ → ℂ} {D : Set ℂ}

theorem coeff_of_bound {f : ℂ → ℂ} {C : ℝ} (hD : IsOpen D) (hf : ContinuousOn f D)
    (h : ∀ z ∈ D, ‖f z‖ ≤ C) :
    ∃ U : Coeff, ∀ᵐ z, z ∈ D → U z = f z := by
  have hm := (aestronglyMeasurable_indicator_iff (μ := volume) hD.measurableSet).mpr
    (hf.aestronglyMeasurable hD.measurableSet)
  have hl : MemLp (D.indicator f) ∞ volume := by
    refine memLp_top_of_bound hm (max C 0) (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]
      exact (h z hz).trans (le_max_left _ _)
    rw [indicator_of_notMem hz, norm_zero]
    exact le_max_right _ _
  refine ⟨hl.toLp _, ?_⟩
  filter_upwards [hl.coeFn_toLp] with z hz hD' using hz.trans (indicator_of_mem hD' _)

theorem local_ratios (hD : IsOpen D) (hg : ∀ z ∈ D, AnalyticAt ℂ G z ∧ deriv G z ≠ 0)
    (hs : HasCompactSupport φ) (hc : ContDiff ℝ 1 φ) :
    ∃ U V : Coeff, ∀ᵐ z, z ∈ D →
      U z = dz (φ ∘ G) z / dz G z ∧ V z = dbar (φ ∘ G) z / dz G z := by
  obtain ⟨C, hC⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hc.continuous_fderiv one_ne_zero)
  have hd : ContDiffOn ℝ 1 G D := fun z hz =>
    ((hg z hz).1.contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  have hd' := hc.comp_contDiffOn hd
  have hn (z) (hz : z ∈ D) : dz G z ≠ 0 := by
    rw [(plane_holomorphic (hg z hz).1.differentiableAt).1]
    exact mul_ne_zero two_ne_zero (hg z hz).2
  have hb (z) (hz : z ∈ D) := ratio_bound (hg z hz).1.differentiableAt
    (hg z hz).2 (hc.differentiable one_ne_zero (G z)) (hC (G z))
  have hf := (contDiffOn_dz (k := 0) hD hd).continuousOn
  obtain ⟨U, hu⟩ := coeff_of_bound hD
    ((contDiffOn_dz (k := 0) hD hd').continuousOn.div hf hn) (fun z hz => (hb z hz).1)
  obtain ⟨V, hv⟩ := coeff_of_bound hD
    ((contDiffOn_dbar (k := 0) hD hd').continuousOn.div hf hn) (fun z hz => (hb z hz).2)
  refine ⟨U, V, ?_⟩
  filter_upwards [hu, hv] with z h₁ h₂ hz using ⟨h₁ hz, h₂ hz⟩

end WP.Analysis.PlanarRegularity.Beltrami
