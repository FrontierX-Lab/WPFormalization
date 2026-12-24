import Papers.WP.Proof.Spectral.ActualCuspDenseEndpoint.AllGenusPlanarWPMean

/-! The true ALL-k density limit acts on integrable length-Jacobian tests,
including the unbounded repetition weight near zero. No expected-value
or endpoint conclusion is an input. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseWaist
open WP WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit

lemma dense_weighted_jacobian_integral_limit (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (gs ns : ℕ → ℕ)
    (hgp : ∀ᶠ j in atTop, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (hz : Tendsto (fun j => (gs j : ℝ) / (ns j : ℝ)) atTop (𝓝 0))
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (f : ℝ → ℝ) (hf : Measurable f)
    (hJac : IntegrableOn (fun t => f t * t) (Icc (0 : ℝ) L₀)) :
    Tendsto (fun j => ∫ t in Icc (0 : ℝ) L₀,
      f t * t * planarCutDensity P (gs j) (ns j) t / (ns j : ℝ)) atTop
      (𝓝 (∫ t in Icc (0 : ℝ) L₀, f t * t * criticalPlanarDensity P G t)) := by
  have hu := all_genus_full_density_uniform_limit P G gs ns hgp hn
    (dense_ratio_of_zero_genus_ratio gs ns hgp hn hz) L₀ hL₀
  have hc := hu.continuousOn (Frequently.of_forall (fun j =>
    (full_planar_density_length_continuous P (gs j) (ns j)).continuousOn))
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hc.norm
  have htarget : ∀ t ∈ Icc (0 : ℝ) L₀, ‖criticalPlanarDensity P G t‖ ≤ max 1 B := by
    intro t ht
    exact (hB ⟨t, ht, rfl⟩).trans (le_max_right _ _)
  have hb := (uniformContinuous_norm.comp_tendstoUniformlyOn hu).eventually_forall_le
    (show max 1 B < max 1 B + 1 by linarith) htarget
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t * t‖ * (max 1 B + 1))
  · exact Eventually.of_forall (fun j => by
      have hm : AEStronglyMeasurable (fun t => (f t * t) *
          (planarCutDensity P (gs j) (ns j) t / (ns j : ℝ)))
          (volume.restrict (Icc (0 : ℝ) L₀)) :=
        (hf.mul measurable_id).aestronglyMeasurable.mul
          (full_planar_density_length_continuous P (gs j) (ns j)).aestronglyMeasurable
      simpa only [mul_div_assoc] using hm)
  · filter_upwards [hb] with j hj
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [mul_div_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_left (hj t ht) (norm_nonneg _)
  · exact hJac.norm.mul_const _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [mul_div_assoc] using (hu.tendsto_at ht).const_mul (f t * t)

end WP.V5.Stage1.RegularizedHeat.CuspDenseWaist
