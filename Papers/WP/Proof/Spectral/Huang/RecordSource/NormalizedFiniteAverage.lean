import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
namespace WP.V5.Spectral.RecordsProof
open MeasureTheory

/-- Any finite reweighting preserves a pointwise uniform bound after division
by its OWN total mass. This uses no Fenchel--Nielsen measure identification.
The explicit finite-measure hypothesis prevents infinity.toReal normalization.
Integrability is proved before the normalized integral is used. -/
theorem normalized_finite_average_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (M : ℝ) (hM : 0≤M)
    (hf : Measurable f) (hbound : ∀x,|f x|≤M) :
    Integrable f μ ∧ |(∫x,f x ∂μ)/(μ Set.univ).toReal|≤M := by
  have hi : Integrable f μ := (integrable_const M).mono' hf.aestronglyMeasurable
    (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using hbound x))
  have hh := norm_integral_le_of_norm_le_const (μ:=μ) (f:=f) (C:=M)
    (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using hbound x))
  refine ⟨hi,?_⟩
  rw [abs_div,abs_of_nonneg ENNReal.toReal_nonneg]
  by_cases hm : (μ Set.univ).toReal=0
  · simpa only [hm,div_zero,abs_zero] using hM
  · apply (div_le_iff₀ (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hm))).mpr
    simpa only [Real.norm_eq_abs,Measure.real] using hh
end WP.V5.Spectral.RecordsProof
