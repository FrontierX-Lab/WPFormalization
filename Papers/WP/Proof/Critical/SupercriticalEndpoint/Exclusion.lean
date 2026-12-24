import Papers.WP.Proof.Critical.SupercriticalEndpoint.Probability
import Papers.WP.Proof.Critical.SupercriticalEndpoint.Rate

/-! The (Q.1) bound gives a negligible measurable event on arbitrary
sequences in the growing-density regime. -/

noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.EndpointCuts
open Set Filter MeasureTheory WP.External WP.Critical
open WP.V5.CompetingCuts WP.V5.CommonBoundary WP.V5.DenseGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open scoped ENNReal Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)

include AC Cuts in
/-- One measurable cover excludes every actual common-boundary cut
allowed by (Q.1), with probability tending to one. -/
theorem original_q_common_boundary_measurable_exclusion
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
        Tendsto (fun i => (ns i : ℝ) / gs i) atTop atTop →
        ∀ u : ℕ → ℝ, (∀ᶠ i in atTop, u i ∈ Ioc (0 : ℝ) (c * denseEpsilon (gs i) (ns i))) →
          ∃ E : (i : ℕ) → Set (G.Moduli (gs i) (ns i) (fun _ => 0)),
            (∀ i, MeasurableSet (E i)) ∧
            Tendsto (fun i => wpProbability G (gs i) (ns i) (E i)) atTop (𝓝 0) ∧
            ∀ᶠ i in atTop, physicalCommonBoundaryCompetingEvent A (gs i) (ns i) (u i) ⊆ E i := by
  obtain ⟨C, c, M, _, hc, hc₁, _, g₀, _, hbound⟩ :=
    original_q_common_boundary_probability_bound A T AC Cuts MI RG
  refine ⟨c, hc, ?_⟩
  intro gs ns hg hd u hu
  have hwindow : ∀ᶠ i in atTop, u i ∈ Ioc (0 : ℝ) (denseEpsilon (gs i) (ns i)) := by
    filter_upwards [hu] with i hi
    have hε : 0 ≤ denseEpsilon (gs i) (ns i) := by
      by_contra! h
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hc.le h.le)) (hi.1.trans_le hi.2)
    exact ⟨hi.1, hi.2.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hc₁ hε)⟩
  have hrate := (endpoint_q1_rate_tendsto_zero gs ns hg hd u hwindow).const_mul C
  have hupper := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrate
  simp only [mul_zero, ENNReal.ofReal_zero] at hupper
  let E := fun i => actualTwoSideCompetingEvent A T (gs i) (ns i) (u i)
  have hbound' := (hg.eventually_ge_atTop g₀).and (hd.eventually_ge_atTop M) |>.and hu
  refine ⟨E, fun i => actual_common_boundary_event_measurable T A AC Cuts MI _ _ _, ?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall (fun _ => zero_le))
    filter_upwards [hbound'] with i hi
    exact (hbound (gs i) (ns i) hi.1.1 hi.1.2 (u i) hi.2).2.2.1
  · filter_upwards [hbound'] with i hi
    exact (hbound (gs i) (ns i) hi.1.1 hi.1.2 (u i) hi.2).2.1

end WP.V5.EndpointCuts
