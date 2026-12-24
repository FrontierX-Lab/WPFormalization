import Papers.WP.Proof.Spectral.ActualSignedIntegrals.PointLowSpectrum
import Papers.WP.Proof.Spectral.CriticalMatching.ActualTruncatedCount
import Papers.WP.Proof.Geometry.ActualCompleteFiniteType

/-! The full subquarter point count is the dimension of the original
positive spectral window plus the constant eigendirection. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory WP.Geometry.HyperbolicModel
open scoped MatrixGroups UpperHalfPlane ENNReal

namespace WP.V5.Stage1.RegularizedHeat.ActualFullSmallSpectrum

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.CriticalMatching WP.V5.Stage1.RegularizedHeat.SignedIntegrals

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

theorem actual_full_small_point_measure_eq_one_add_finrank
    (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    pointSpectralMeasure (ActualOperator.laplacian Γ hG) (Ico 0 (1 / 4)) =
      ((1 + Module.finrank ℂ (actualWindowSpace Γ hG (1 / 4)) : ℕ) : ℝ≥0∞) := by
  let : IsFiniteMeasure (ActualPDE.surfaceArea Γ) := ⟨hf.lt_top⟩
  let L := ActualOperator.laplacian Γ hG
  have hA := congrArg (fun μ : Measure ℝ => μ univ) (actual_point_spectrum_restrict_subquarter Γ hG)
  have hWindow : ({e : ActualOperator.LowEnergy | e.val ≤ 1 / 4} : Set ActualOperator.LowEnergy) = univ :=
    eq_univ_of_forall fun e => e.property.2.le
  change ((pointSpectralMeasure L).restrict (Ico 0 (1 / 4))) univ =
    (Measure.dirac (0 : ℝ) +
      Measure.map (fun e : ActualOperator.LowEnergy => e.val) (ActualOperator.lowEnergyMeasure Γ hG) : Measure ℝ) univ at hA
  rw [Measure.restrict_apply_univ, Measure.add_apply, Measure.dirac_apply_of_mem (mem_univ _),
    Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ, ← hWindow,
    actualLowMeasure_window_eq_finrank Γ hG] at hA
  simpa only [Nat.cast_add, Nat.cast_one] using hA

/-- The topological step can be supplied as a finite dimension inequality
on the exact original positive spectral window. -/
theorem actual_full_small_point_bound_iff_window_finrank_bound
    (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    pointSpectralMeasure (ActualOperator.laplacian Γ hG) (Ico 0 (1 / 4)) ≤
        (CompleteFiniteType.negativeEuler Γ hf : ℝ≥0∞) ↔
      1 + Module.finrank ℂ (actualWindowSpace Γ hG (1 / 4)) ≤ CompleteFiniteType.negativeEuler Γ hf := by
  rw [actual_full_small_point_measure_eq_one_add_finrank Γ hG hf]
  exact_mod_cast Iff.rfl

end WP.V5.Stage1.RegularizedHeat.ActualFullSmallSpectrum
