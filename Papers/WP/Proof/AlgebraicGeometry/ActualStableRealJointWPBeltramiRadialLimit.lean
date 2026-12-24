import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiFlux

/-! Passage to the limit in the two complementary radial shells. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

theorem ae_norm_ne (r : ℝ) : ∀ᵐ z : ℂ, ‖z‖ ≠ r := by
  rw [ae_iff]
  simpa only [ne_eq, not_not, sphere, dist_zero_right] using
    Measure.addHaar_sphere volume (0 : ℂ) r

theorem towards_one : Tendsto (fun r : ℝ => r⁻¹) (𝓝[<] 1) (𝓝 1) := by
  simpa only [inv_one, id_eq] using
    ((tendsto_nhdsWithin_of_tendsto_nhds (s := Iio (1 : ℝ)) tendsto_id).inv₀ one_ne_zero)

theorem radial_limit {f : ℂ → ℂ} (hi : Integrable f) {R : ℝ}
    (hf : ∀ z, R ≤ ‖z‖ → f z = 0) :
    Tendsto (fun r : ℝ =>
      (∫ z in {z | ‖z‖ ∈ Ioo 0 r}, f z) + ∫ z in {z | ‖z‖ ∈ Ioo r⁻¹ R}, f z)
      (𝓝[<] 1) (𝓝 (∫ z, f z)) := by
  let g (r : ℝ) := {z : ℂ | ‖z‖ ∈ Ioo 0 r}.indicator f
  let k (r : ℝ) := {z : ℂ | ‖z‖ ∈ Ioo r⁻¹ R}.indicator f
  have hs (a b : ℝ) : MeasurableSet {z : ℂ | ‖z‖ ∈ Ioo a b} :=
    measurableSet_Ioo.preimage measurable_norm
  have hg (r : ℝ) : Integrable (g r) := hi.indicator (hs _ _)
  have hk (r : ℝ) : Integrable (k r) := hi.indicator (hs _ _)
  simp_rw [← integral_indicator (hs _ _)]
  have he (r : ℝ) : (∫ z, g r z) + ∫ z, k r z = ∫ z, g r z + k r z :=
    (integral_add (hg r) (hk r)).symm
  change Tendsto (fun r => (∫ z, g r z) + ∫ z, k r z) _ _
  simp_rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z‖ + ‖f z‖)
    (Eventually.of_forall fun r => ((hg r).add (hk r)).aestronglyMeasurable)
    (Eventually.of_forall fun r => Eventually.of_forall fun z =>
      (norm_add_le _ _).trans (add_le_add (norm_indicator_le_norm_self _ _)
        (norm_indicator_le_norm_self _ _))) (hi.norm.add hi.norm) ?_
  filter_upwards [ae_norm_ne 0, ae_norm_ne 1] with z h₀ h₁
  have hz : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm h₀)
  apply tendsto_const_nhds.congr'
  rcases h₁.lt_or_gt with h|h
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h),
      towards_one.eventually (lt_mem_nhds h)] with r hr hs'
    simp [g, k, norm_pos_iff.mp hz, hr, (not_lt_of_ge hs'.le)]
  filter_upwards [self_mem_nhdsWithin, towards_one.eventually (gt_mem_nhds h)] with r hr hs'
  have hr' : r < 1 := hr
  have hnot : ¬ ‖z‖ < r := not_lt_of_ge (hr'.trans h).le
  by_cases hp : ‖z‖ < R
  · simp [g, k, hnot, hs', hp]
  simp [g, k, hnot, hp, hf z (le_of_not_gt hp)]

end WP.Analysis.PlanarRegularity.Beltrami
