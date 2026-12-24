import Math.Probability.AlmostSureContinuousMappingMeasure
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Bounded almost everywhere continuous tests of finite measures

Weak convergence of finite measures preserves the integral of a fixed bounded
Borel function at measures for which that function is almost everywhere
continuous. Normalization reduces the nonzero case to the probability
continuous mapping theorem; the zero measure is handled by the total mass.
-/

noncomputable section

namespace WP.Probability

open MeasureTheory Filter Set
open scoped NNReal _root_.Topology

/-- A bounded Borel test which is almost everywhere continuous under the limit
defines a continuous integral at that probability measure. -/
theorem continuousAt_probability_integral_bounded_of_ae_continuous
    (μ : ProbabilityMeasure ℝ≥0) (h : ℝ≥0 → ℝ)
    (hmeas : Measurable h) (hbound : ∃ C : ℝ, ∀ x, ‖h x‖ ≤ C)
    (hcont : ∀ᵐ x ∂(μ : Measure ℝ≥0), ContinuousAt h x) :
    ContinuousAt (fun ν : ProbabilityMeasure ℝ≥0 => ∫ x, h x ∂(ν : Measure ℝ≥0)) μ := by
  obtain ⟨C, hC⟩ := hbound
  let f : ℝ≥0 → Icc (-C) C := fun x => ⟨h x, abs_le.mp (by simpa using hC x)⟩
  have hfmeas : Measurable f := hmeas.subtype_mk
  have hfcont : ∀ᵐ x ∂(μ : Measure ℝ≥0), ContinuousAt f x := by
    filter_upwards [hcont] with x hx
    exact hx.codRestrict _
  have hmap : ContinuousAt (fun ν : ProbabilityMeasure ℝ≥0 => ν.map f) μ :=
    probabilityMeasure_tendsto_map_of_ae_continuous tendsto_id hfmeas hfcont
  let test : C(Icc (-C) C, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have heq (ν : ProbabilityMeasure ℝ≥0) :
      (∫ x, test x ∂(ν.map f : Measure (Icc (-C) C))) =
        ∫ x, h x ∂(ν : Measure ℝ≥0) := by
    change (∫ x, test x ∂Measure.map f (ν : Measure ℝ≥0)) = _
    exact integral_map_of_stronglyMeasurable hfmeas test.continuous.stronglyMeasurable
  have hlim :=
    (ProbabilityMeasure.continuous_integral_continuousMap test).continuousAt.comp hmap
  simpa only [Function.comp_def, heq] using hlim

/-- A finite measure is its total mass times its normalized probability law,
also at mass zero. This identity requires no measurability assumption on the test. -/
theorem integral_eq_mass_mul_normalize (μ : FiniteMeasure ℝ≥0) (h : ℝ≥0 → ℝ) :
    (∫ x, h x ∂(μ : Measure ℝ≥0)) =
      (μ.mass : ℝ) * ∫ x, h x ∂(μ.normalize : Measure ℝ≥0) := by
  have hmeasure : (μ : Measure ℝ≥0) = μ.mass • (μ.normalize : Measure ℝ≥0) :=
    congrArg FiniteMeasure.toMeasure μ.self_eq_mass_smul_normalize
  rw [hmeasure, integral_smul_nnreal_measure]
  rfl

/-- Weak finite-measure convergence preserves bounded Borel pairings at every
measure where the integrand is almost everywhere continuous. -/
theorem continuousAt_integral_bounded_of_ae_continuous
    (μ : FiniteMeasure ℝ≥0) (h : ℝ≥0 → ℝ)
    (hmeas : Measurable h) (hbound : ∃ C : ℝ, ∀ x, ‖h x‖ ≤ C)
    (hcont : ∀ᵐ x ∂(μ : Measure ℝ≥0), ContinuousAt h x) :
    ContinuousAt (fun ν : FiniteMeasure ℝ≥0 => ∫ x, h x ∂(ν : Measure ℝ≥0)) μ := by
  by_cases hzero : μ = 0
  · subst μ
    obtain ⟨C, hC⟩ := hbound
    have hlim : Tendsto (fun ν : FiniteMeasure ℝ≥0 => C * (ν.mass : ℝ)) (𝓝 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (NNReal.continuous_coe.continuousAt.tendsto.comp
          (FiniteMeasure.continuous_mass.continuousAt (x := (0 : FiniteMeasure ℝ≥0))))
    have hnorm (ν : FiniteMeasure ℝ≥0) :
        ‖∫ x, h x ∂(ν : Measure ℝ≥0)‖ ≤ C * (ν.mass : ℝ) :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall hC)
    simpa [ContinuousAt] using squeeze_zero_norm hnorm hlim
  · have hnormalized : ∀ᵐ x ∂(μ.normalize : Measure ℝ≥0), ContinuousAt h x := by
      rw [μ.toMeasure_normalize_eq_of_nonzero hzero]
      exact Measure.ae_smul_measure hcont _
    have hi := continuousAt_probability_integral_bounded_of_ae_continuous
      μ.normalize h hmeas hbound hnormalized
    have hn : ContinuousAt (fun ν : FiniteMeasure ℝ≥0 => ν.normalize) μ :=
      FiniteMeasure.tendsto_normalize_of_tendsto tendsto_id hzero
    have hm : ContinuousAt (fun ν : FiniteMeasure ℝ≥0 => (ν.mass : ℝ)) μ :=
      NNReal.continuous_coe.continuousAt.comp FiniteMeasure.continuous_mass.continuousAt
    have hp : ContinuousAt
        (fun ν : FiniteMeasure ℝ≥0 =>
          (ν.mass : ℝ) * ∫ x, h x ∂(ν.normalize : Measure ℝ≥0)) μ :=
      hm.mul (hi.comp hn)
    simpa only [← integral_eq_mass_mul_normalize] using hp

end WP.Probability
