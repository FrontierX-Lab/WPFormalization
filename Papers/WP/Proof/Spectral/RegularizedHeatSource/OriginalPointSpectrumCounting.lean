import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalPointSpectralBasis
import Mathlib.MeasureTheory.Measure.Count

/-! Counting the smooth original orthonormal modes gives precisely the
unchanged point spectral measure with every actual multiplicity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal

namespace WP.V5.Stage1.RegularizedHeat

open WP.V5.Task2.CriticalMoving ActualOperator PartialSpectral
open WP.V5.Stage1.CriticalMatching WP.V5.Spectral.FunnelSmallSpectrumProof

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hG : GraphSingleValued (closedDifferentialGraph Γ))
  [hFinite : IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
include hFinite

local notation "A" => laplacian Γ hG
local instance originalPointCountingSpace : MeasurableSpace (OriginalPointMode Γ hG) := ⊤
local instance originalPointCountingSingleton : MeasurableSingletonClass (OriginalPointMode Γ hG) :=
  ⟨fun _ => trivial⟩

/-- The energy of an actual orthonormal original point mode pushes
counting measure to the full original point spectral measure. -/
theorem original_point_modes_counting_measure :
    MeasurePreserving (fun z : OriginalPointMode Γ hG => z.1.val)
      Measure.count (pointSpectralMeasure A) := by
  classical
  let e (z : OriginalPointMode Γ hG) := z.1.val
  have he : Measurable e := fun _ _ => trivial
  refine ⟨he,?_⟩
  ext s hs
  rw [Measure.map_apply he hs,Measure.count,Measure.sum_apply _ (he hs),
    pointSpectralMeasure,Measure.sum_apply _ hs]
  simp only [Measure.dirac_apply' _ (he hs),Measure.dirac_apply' _ hs,Measure.smul_apply,smul_eq_mul]
  let E := {x : ℝ | IsEigenvalue A x}
  let f (x : ℝ) : ℝ≥0∞ := multiplicity A x*s.indicator (fun _ => 1) x
  have hS : ∑' z : OriginalPointMode Γ hG,(e ⁻¹' s).indicator (fun _ => (1:ℝ≥0∞)) z =
      ∑' x : E,∑' k : Fin (Module.finrank ℂ (eigenspace A x.val)),s.indicator (fun _ => (1:ℝ≥0∞)) x.val :=
    ENNReal.tsum_sigma' _
  change (∑' z : OriginalPointMode Γ hG,(e ⁻¹' s).indicator (fun _ => (1:ℝ≥0∞)) z)=∑' x,f x
  rw [hS]
  have hAt (x : E) :
      (∑' k : Fin (Module.finrank ℂ (eigenspace A x.val)),s.indicator (fun _ => (1:ℝ≥0∞)) x.val)=f x.val := by
    letI : FiniteDimensional ℂ (eigenspace A x.val) := finite_dimensional_actual_eigenspace Γ hG x.val
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp [f,PartialSpectral.multiplicity,extendedDimension_eq_finrank]
  simp_rw [hAt]
  rw [tsum_subtype]
  apply tsum_congr
  intro x
  by_cases hx : x∈E
  · simpa [f,hx]
  · have hz : eigenspace A x=⊥ := by
      by_contra! hn
      exact hx hn
    simp [f,hx,PartialSpectral.multiplicity,hz,extendedDimension_bot]

/-- Any integrable test of the actual point energies admits the original
orthonormal mode sum, with no repeated energies removed. -/
theorem original_point_modes_integral (f : ℝ→ℝ) (hf : Integrable f (pointSpectralMeasure A)) :
    (∫ x,f x ∂pointSpectralMeasure A)=
      ∑' z : OriginalPointMode Γ hG, f z.1.val := by
  let _ : Countable (OriginalPointMode Γ hG) := original_point_mode_countable Γ hG
  have h := original_point_modes_counting_measure Γ hG
  have hI : Integrable (fun z : OriginalPointMode Γ hG => f z.1.val) Measure.count :=
    h.integrable_comp_of_integrable hf
  rw [←h.map_eq,integral_map h.measurable.aemeasurable
    (h.map_eq.symm ▸ hf.aestronglyMeasurable)]
  rw [integral_countable hI]
  simp only [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul,Function.comp_def]

/-- A nonnegative integrable point test has summable weights in the
original orthonormal mode enumeration. -/
theorem original_point_modes_summable (f : ℝ→ℝ) (hf₀ : ∀ x,0≤f x)
    (hf : Integrable f (pointSpectralMeasure A)) :
    Summable (fun z : OriginalPointMode Γ hG => f z.1.val) := by
  have hI := (original_point_modes_counting_measure Γ hG).integrable_comp_of_integrable hf
  simpa only [Function.comp_def,Real.norm_of_nonneg (hf₀ _)] using (integrable_count_iff.mp hI)

end WP.V5.Stage1.RegularizedHeat
