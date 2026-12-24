import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutProfile

/-! Passage from smooth cutoff slopes to a weak length inequality without atom assumptions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

open ComplexEtale

variable {d : ℕ}
local notation "V" => RealModel d

namespace Surgery

open MeasureTheory Set

theorem factor_limit (a t : ℝ) :
    Tendsto (fun δ => factor a δ t) (𝓝[>] (0 : ℝ)) (𝓝 (if a ≤ t then (1 : ℝ) else 0)) := by
  apply tendsto_nhds_of_eventually_eq
  split_ifs with h
  · filter_upwards [self_mem_nhdsWithin] with δ hδ using (correction_zero hδ h).2
  have ht : 0 < a - t := sub_pos.mpr (not_le.mp h)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds ht)] with δ hδ h'
  exact (correction_exact hδ (by linarith [show δ < a - t from h'] : t + δ < a)).2

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {μ F : X → ℝ}

theorem factor_integrable (hμ : Measurable μ) (hF : Integrable F ν) (a δ : ℝ) :
    Integrable (fun x => factor a δ (μ x) * F x) ν := by
  obtain ⟨B, hB, hb⟩ := factor_bound
  apply (hF.norm.const_mul B).mono'
  · exact ((factor_continuous a δ).measurable.comp hμ).aestronglyMeasurable.mul
      hF.aestronglyMeasurable
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb _ _ _) (norm_nonneg _)

theorem factor_integral (hμ : Measurable μ) (hF : Integrable F ν) (a : ℝ) :
    Tendsto (fun δ => ∫ x, factor a δ (μ x) * F x ∂ν)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in {x | a ≤ μ x}, F x ∂ν)) := by
  obtain ⟨B, hB, hb⟩ := factor_bound
  rw [← integral_indicator (measurableSet_le measurable_const hμ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => B * ‖F x‖)
    (Eventually.of_forall fun δ => (factor_integrable hμ hF a δ).aestronglyMeasurable)
    ?_ (hF.norm.const_mul B) ?_
  · filter_upwards with δ
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb _ _ _) (norm_nonneg _)
  filter_upwards with x
  have h := (factor_limit a (μ x)).mul_const (F x)
  by_cases hx : a ≤ μ x <;> simpa [hx, Set.indicator] using h

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
