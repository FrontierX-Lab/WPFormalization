import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineKernel.ActualProbabilityKernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualStationaryInvariance
import Papers.WP.Proof.RandomGeometry.V5BCNative.Doeblin.Actual

/-! Stationarity and the literal Doeblin lower bound for the SAME actual
probability kernel. No infinite trajectory is required or supplied. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.SpineKernel
open Set MeasureTheory ProbabilityTheory
open WP.V5.Brownian.StationaryAnalytic

theorem actualSpineKernel_invariant : Kernel.Invariant actualSpineKernel actualStationaryMeasure := by
  unfold Kernel.Invariant
  ext A hA
  rw [Measure.bind_apply hA actualSpineKernel.aemeasurable,actualStationaryMeasure_apply]
  let B:Set ℝ:=(Subtype.val:SpineType→ℝ) '' A
  have hB:MeasurableSet B:=(MeasurableEmbedding.subtype_coe measurableSet_Ico).measurableSet_image.mpr hA
  have hrow (θ:SpineType):actualSpineKernel θ A=
      ∫⁻b in B∩Ico 0 Real.pi,ENNReal.ofReal (spineTransitionDensity θ.val b) := by
    rw [actualSpineKernel_apply_set,spineTransitionMeasure,withDensity_apply _ hB,
      Measure.restrict_restrict hB]
  simp_rw [hrow]
  rw [actualStationaryMeasure]
  rw [lintegral_subtype_comap (μ:=stationaryTypeMeasure) measurableSet_Ico
    (fun θ:ℝ=>∫⁻b in B∩Ico 0 Real.pi,ENNReal.ofReal (spineTransitionDensity θ b)),
    stationary_restrict_self]
  rw [stationaryTypeMeasure,lintegral_withDensity_eq_lintegral_mul_non_measurable
    (volume.restrict (Ico 0 Real.pi))
    actual_stationary_density_continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  exact stationary_density_invariant_proved B hB

theorem actualSpineKernel_doeblin : ∃ε:ℝ,0<ε ∧ ε≤1 ∧
    ∀θ:SpineType,ENNReal.ofReal ε • actualStationaryMeasure≤actualSpineKernel θ := by
  obtain ⟨ε,he,he1,hminor⟩:=WP.V5.Brownian.Doeblin.spine_doeblin_proved
  refine ⟨ε,he,he1,?_⟩
  intro θ
  apply Measure.le_iff.mpr
  intro A _
  rw [Measure.smul_apply,smul_eq_mul,actualStationaryMeasure_apply,actualSpineKernel_apply_set]
  have h:=hminor θ ((Subtype.val:SpineType→ℝ) '' A)
  simpa only [Measure.smul_apply,smul_eq_mul] using h

end WP.V5.Brownian.SpineKernel
