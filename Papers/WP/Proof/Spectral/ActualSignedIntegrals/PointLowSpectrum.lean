import Papers.WP.Proof.Spectral.OriginalRayleigh.Constant
import Papers.WP.Proof.Spectral.CriticalMatching.FiniteEigenspaceDimension
import Papers.WP.Proof.Spectral.V5FiniteAreaSpectralStatements

/-! The literal original subquarter point measure and its zero eigendirection. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat.SignedIntegrals

open Set MeasureTheory WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.CriticalMatching WP.V5.Spectral.OriginalRayleigh
open scoped MatrixGroups UpperHalfPlane NNReal ENNReal

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
  (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

private theorem zero_multiplicity_one : multiplicity (ActualOperator.laplacian Γ hG) 0 = 1 := by
  let _ := ActualOperator.finite_area_eigenspaces Γ hG 0
  unfold PartialSpectral.multiplicity
  rw [extendedDimension_eq_finrank, ActualOperator.zero_eigenspace_eq_constants Γ hG]
  change ((Module.finrank ℂ (Submodule.span ℂ {ActualOperator.oneL2 Γ}) : ℕ) : ℝ≥0∞) = 1
  rw [finrank_span_singleton (source_oneL2_ne_zero Γ), Nat.cast_one]

/-- Restricting the actual full point spectrum to the subquarter range
yields exactly the positive source measure plus one Dirac mass at zero. -/
theorem actual_point_spectrum_restrict_subquarter :
    (pointSpectralMeasure (ActualOperator.laplacian Γ hG)).restrict (Ico 0 (1/4)) =
      Measure.dirac (0:ℝ) +
        Measure.map (fun t : ActualOperator.LowEnergy => t.val) (ActualOperator.lowEnergyMeasure Γ hG) := by
  classical
  let L := ActualOperator.laplacian Γ hG
  let e₀ : ActualOperator.LowEnergy := ⟨0,by norm_num⟩
  ext s hs
  let C := Ico (0:ℝ) (1/4)
  let D : Set ActualOperator.LowEnergy := Subtype.val ⁻¹' s
  have hD : MeasurableSet D := measurable_subtype_coe hs
  let f (x : ℝ) : ℝ≥0∞ := multiplicity L x * (Measure.dirac x) s
  have hleft : ((pointSpectralMeasure L).restrict C) s = ∑' t : ActualOperator.LowEnergy, f t.val := by
    rw [Measure.restrict_apply hs, pointSpectralMeasure,
      Measure.sum_apply _ (hs.inter measurableSet_Ico), tsum_subtype C f]
    apply tsum_congr
    intro x
    rw [Measure.smul_apply]
    by_cases hx : x ∈ C
    · rw [Set.indicator_of_mem hx, Measure.dirac_apply' _ (hs.inter measurableSet_Ico)]
      simp only [f, Measure.dirac_apply' _ hs]
      by_cases h : x ∈ s
      · have hh : x ∈ s ∩ C := ⟨h,hx⟩
        rw [Set.indicator_of_mem hh,Set.indicator_of_mem h]
        rfl
      · have hh : x ∉ s ∩ C := fun h' => h h'.1
        rw [Set.indicator_of_notMem hh,Set.indicator_of_notMem h]
        rfl
    · rw [Set.indicator_of_notMem hx, Measure.dirac_apply' _ (hs.inter measurableSet_Ico)]
      have hn : x ∉ s ∩ C := fun h => hx h.2
      rw [Set.indicator_of_notMem hn, smul_eq_mul, mul_zero]
  have hright : ((Measure.map (fun t : ActualOperator.LowEnergy => t.val)
        (ActualOperator.lowEnergyMeasure Γ hG)) s) =
      ∑' t : ActualOperator.LowEnergy, if 0 < t.val then f t.val else 0 := by
    rw [Measure.map_apply measurable_subtype_coe hs]
    change ActualOperator.lowEnergyMeasure Γ hG D = _
    rw [ActualOperator.lowEnergyMeasure, Measure.sum_apply _ hD]
    apply tsum_congr
    intro e
    by_cases he : 0 < e.val
    · rw [ite_eq_left he, ite_eq_left he, Measure.smul_apply, Measure.dirac_apply' _ hD]
      simp only [f, Measure.dirac_apply' _ hs]
      rfl
    · simp [he]
  rw [hleft, Measure.add_apply, hright]
  have hterm (t : ActualOperator.LowEnergy) :
      f t.val = (if t = e₀ then Measure.dirac (0:ℝ) s else 0) +
        if 0 < t.val then f t.val else 0 := by
    by_cases ht : 0 < t.val
    · have ht' : t ≠ e₀ := fun e => (ne_of_gt ht) (congrArg Subtype.val e)
      simp [ht, ht']
    · have hz : t.val = 0 := le_antisymm (le_of_not_gt ht) t.property.1
      have he : t = e₀ := Subtype.ext hz
      simp [he, f, e₀, L, zero_multiplicity_one Γ hG]
  calc
    (∑' t : ActualOperator.LowEnergy, f t.val) =
        ∑' t : ActualOperator.LowEnergy, ((if t = e₀ then Measure.dirac (0:ℝ) s else 0) +
          (if 0 < t.val then f t.val else 0)) := tsum_congr hterm
    _ = _ := by rw [ENNReal.tsum_add, tsum_ite_eq]

end WP.V5.Stage1.RegularizedHeat.SignedIntegrals
