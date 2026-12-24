import Papers.WP.Proof.Geometry.ActualModifiedArea.PointedRootMeasurability
import Papers.WP.Proof.Geometry.WeakProbabilityBorel
import Papers.WP.Proof.Local.DoublyPointedSurface.Countability

/-! The finite mixture in N.2: bias the original WP sphere by the actual
modified area and then sample a uniform root in that same filled surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped ENNReal

universe u v w z

namespace WP.V5.Spectral.ModifiedArea

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.Joint
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.DenseEndpoint
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactGlobal
open WP.V5.Geometry.ConformalNormal.MetricConstruction

local instance areaBiasProperGHPMetric : MetricSpace ProperGHP := properClassMetric
local instance areaBiasProperGHPSecondCountable : SecondCountableTopology ProperGHP := WP.V5.Local.DoubleSurface.properGHP_secondCountable

local instance areaBiasRootLawBorel : BorelSpace (ProbabilityMeasure ProperGHP) :=
  WP.V5.MeasuredProbability.borelSpace_probabilityMeasure

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B)
  (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) (Slices : ClassicalBorderedSlices W)
  {n : ℕ} (hn : 3 ≤ n) (hs : WP.Stable 0 n)

private def wpSphereProbability : ProbabilityMeasure (G.Moduli 0 n (fun _ => 0)) :=
  ⟨wpProbability G 0 n,
    WP.V5.CoefficientsVolume.actual_wp_probability P G 0 n hs (by omega)⟩

include MI Slices hn in
private theorem wp_filled_new_root_mean_ne_zero_ne_top :
    let V := newFilledRootKernel W hs (wpFilledProperGHPObservation W hs)
    (∫⁻ X, V X univ ∂wpProbability G 0 n) ≠ 0 ∧
      (∫⁻ X, V X univ ∂wpProbability G 0 n) ≠ ⊤ := by
  dsimp only
  simp_rw [new_filled_root_mass W hs _ (measurable_wpFilledProperGHPObservation W hs)]
  let : IsProbabilityMeasure (wpProbability G 0 n) :=
    WP.V5.CoefficientsVolume.actual_wp_probability P G 0 n hs (by omega)
  obtain ⟨C, _, hC⟩ := wpModifiedArea_sphere_lintegral_bound W T MI Slices
  have hlower := lintegral_mono (μ := wpProbability G 0 n) (wp_modified_area_lower W hs)
  rw [lintegral_const, measure_univ, mul_one] at hlower
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact ⟨((ENNReal.ofReal_pos.mpr (mul_pos capLowerMass_positive hn')).trans_le
    hlower).ne', ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC n hn hs)⟩

/-- The original WP distribution with density equal to the modified area
divided by its WP expectation. -/
def wpNewAreaBiasedSurfaceLaw : ProbabilityMeasure (G.Moduli 0 n (fun _ => 0)) :=
  let hmean := wp_filled_new_root_mean_ne_zero_ne_top W T MI Slices hn hs
  newAreaBiasedSurfaceLaw (wpSphereProbability (G := G) hn hs)
    (newFilledRootKernel W hs (wpFilledProperGHPObservation W hs)) hmean.1 hmean.2

/-- Reading the distribution of the individual root laws from the true
area-biased WP law gives exactly the annealed new-area root law of N.2. -/
theorem wp_new_filled_root_barycenter (Q : QuotientClassicalGeometry) :
    (probabilityLawBarycenter ((wpNewAreaBiasedSurfaceLaw W T MI Slices hn hs).map
      (wpUniformNewRootLaw W hn hs (wpFilledProperGHPObservation W hs)
        (measurable_wpFilledProperGHPObservation W hs))) : Measure ProperGHP) =
      newFilledRootLaw W hs (wpFilledProperGHPObservation W hs) := by
  let S := wpFilledProperGHPObservation W hs
  let V := newFilledRootKernel W hs S
  have hS := measurable_wpFilledProperGHPObservation W hs
  have hMass : ∀ X, V X univ = wpModifiedArea W hs X :=
    new_filled_root_mass W hs S hS
  have hArea (X : G.Moduli 0 n (fun _ => 0)) : V X univ ≠ 0 ∧ V X univ ≠ ⊤ := by
    rw [hMass]
    refine ⟨?_, ?_⟩
    · have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      exact ((ENNReal.ofReal_pos.mpr (mul_pos capLowerMass_positive hn')).trans_le
        (wp_modified_area_lower W hs X)).ne'
    · rw [wpModifiedArea_eq]
      exact modified_area_finite ((W.typeData 0 n hs).sourceCusps X)
  have hNew : AEMeasurable V (wpSphereProbability (G := G) hn hs : Measure _) :=
    (measurable_wp_filled_root_kernels W hs Q).2.aemeasurable
  let hmean := wp_filled_new_root_mean_ne_zero_ne_top W T MI Slices hn hs
  change (probabilityLawBarycenter ((newAreaBiasedSurfaceLaw
    (wpSphereProbability (G := G) hn hs) V hmean.1 hmean.2).map
      (uniformNewRootLaw V hArea)) : Measure ProperGHP) = _
  rw [new_area_biased_root_barycenter_of_aemeasurable _ V hNew hArea hmean.1 hmean.2]
  simp_rw [hMass]
  rfl

/-- Equation (N.5) on the original pointed measured quotient, with its
new-root measure given by the literal area-biased barycenter. -/
theorem wp_area_biased_root_domination (Q : QuotientClassicalGeometry) :
    ∃ E : ℝ, 0 < E ∧ ∀ τ : ℝ, 0 ≤ τ → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (hn : 3 ≤ n) (hs : WP.Stable 0 n) (f : ProperGHP → ℝ≥0∞),
        Measurable f → (∀ c, f c ≤ 1) →
      (∫⁻ c, f c ∂oldFilledRootLaw W hs (wpFilledProperGHPObservation W hs)) ≤
        ENNReal.ofReal C * (∫⁻ c, f c ∂(probabilityLawBarycenter
          ((wpNewAreaBiasedSurfaceLaw W T MI Slices hn hs).map
            (wpUniformNewRootLaw W hn hs (wpFilledProperGHPObservation W hs)
              (measurable_wpFilledProperGHPObservation W hs))) : Measure ProperGHP)) +
          ENNReal.ofReal (E * Real.exp (-τ)) := by
  obtain ⟨E, hE, h⟩ := wp_filled_root_law_domination (Ω := ProperGHP) W T MI Slices
  refine ⟨E, hE, fun τ hτ => ?_⟩
  obtain ⟨C, hC, hbound⟩ := h τ hτ
  refine ⟨C, hC, fun n hn hs f hf hUnit => ?_⟩
  rw [wp_new_filled_root_barycenter W T MI Slices hn hs Q]
  let hRead := measurable_wp_filled_root_kernels W hs Q
  exact hbound n hn hs (wpFilledProperGHPObservation W hs)
    (measurable_wpFilledProperGHPObservation W hs) hRead.1.aemeasurable
    hRead.2.aemeasurable f hf hUnit

private abbrev FinitePositiveFilledRootMean (h : SmoothCompactMetricTarget) : Prop :=
  let V := newFilledRootKernel W hs (wpFilledProperGHPObservationWithMetricDictionary W hs h)
  (∫⁻ X, V X univ ∂wpProbability G 0 n) ≠ 0 ∧
    (∫⁻ X, V X univ ∂wpProbability G 0 n) ≠ ⊤

/-- The original area-biased mixture, with the normalization witnesses
shown separately from the resulting measure. -/
private def wpNewRootBarycenterWithMetricDictionary (h : SmoothCompactMetricTarget)
    (hRead : MeasurableFilledState W hs (wpFilledProperGHPObservationWithMetricDictionary W hs h))
    (hMean : FinitePositiveFilledRootMean W hs h) : Measure ProperGHP :=
  let observe := wpFilledProperGHPObservationWithMetricDictionary W hs h
  probabilityLawBarycenter ((newAreaBiasedSurfaceLaw (wpSphereProbability (G := G) hn hs)
    (newFilledRootKernel W hs observe) hMean.1 hMean.2).map
      (wpUniformNewRootLaw W hn hs observe hRead))

include T MI Slices in
/-- The exact new-root barycenter with its original metric and finite
positive normalization produced by the proof. -/
theorem wp_new_filled_root_barycenter_with_metric_dictionary (Q : QuotientClassicalGeometry) :
    ∃ h : SmoothCompactMetricTarget,
    ∃ hRead : MeasurableFilledState W hs (wpFilledProperGHPObservationWithMetricDictionary W hs h),
    ∃ hMean : FinitePositiveFilledRootMean W hs h,
      wpNewRootBarycenterWithMetricDictionary W hn hs h hRead hMean =
        newFilledRootLaw W hs (wpFilledProperGHPObservationWithMetricDictionary W hs h) :=
  ⟨Classical.smooth_compact_metric_dictionary, measurable_wpFilledProperGHPObservation W hs,
    wp_filled_new_root_mean_ne_zero_ne_top W T MI Slices hn hs,
    wp_new_filled_root_barycenter W T MI Slices hn hs Q⟩

include T MI Slices in
/-- The same old-root domination bound on the original area-biased
barycenter, with its metric and normalization proved internally. -/
theorem wp_area_biased_root_domination_with_metric_dictionary (Q : QuotientClassicalGeometry) :
    ∃ h : SmoothCompactMetricTarget,
    ∃ E : ℝ, 0 < E ∧ ∀ τ : ℝ, 0 ≤ τ → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (hn : 3 ≤ n) (hs : WP.Stable 0 n) (f : ProperGHP → ℝ≥0∞),
      Measurable f → (∀ c, f c ≤ 1) →
      ∃ hRead : MeasurableFilledState W hs (wpFilledProperGHPObservationWithMetricDictionary W hs h),
      ∃ hMean : FinitePositiveFilledRootMean W hs h,
        (∫⁻ c, f c ∂oldFilledRootLaw W hs (wpFilledProperGHPObservationWithMetricDictionary W hs h)) ≤
          ENNReal.ofReal C * (∫⁻ c, f c ∂wpNewRootBarycenterWithMetricDictionary W hn hs h hRead hMean) +
            ENNReal.ofReal (E * Real.exp (-τ)) := by
  obtain ⟨E, hE, hBound⟩ := wp_area_biased_root_domination W T MI Slices Q
  refine ⟨Classical.smooth_compact_metric_dictionary, E, hE, fun τ hτ => ?_⟩
  obtain ⟨C, hC, h⟩ := hBound τ hτ
  refine ⟨C, hC, fun n hn hs f hf hUnit => ?_⟩
  exact ⟨measurable_wpFilledProperGHPObservation W hs,
    wp_filled_new_root_mean_ne_zero_ne_top W T MI Slices hn hs, h n hn hs f hf hUnit⟩

end WP.V5.Spectral.ModifiedArea
