import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.MeasureAndDimension
import Papers.WP.Proof.Spectral.RawLowSpace.RawSpace
import Papers.WP.Proof.Spectral.NormalWeakH1RealForm.RealForm
import Papers.WP.Proof.Spectral.OperatorFormCore.RealEigenspan

/-! Exact finite-dimensional real and complex carriers of the full small
spectral space on the original quotient. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Set MeasureTheory WP.Geometry.HyperbolicModel
open scoped MatrixGroups UpperHalfPlane ENNReal

namespace WP.V5.Stage1.RegularizedHeat.ActualFullSmallSpectrum

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.CriticalMatching
open WP.V5.Spectral.OperatorFormCore WP.V5.Spectral.RawLowSpace WP.V5.Spectral.WeakRealForm

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

local notation "A" => ActualOperator.laplacian Γ hG

/-- The literal spectral span on the operator domain maps onto the actual
positive window with its original constant mode. -/
theorem fullSmallEigenspan_map_eq_windowPlusConstant
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)] :
    (realEigenspan A (Ico 0 (1 / 4))).map (A).domain.subtype = windowPlusConstant Γ hG (1 / 4) := by
  classical
  rw [realEigenspan, Submodule.map_iSup, windowPlusConstant]
  change (⨆ e : ActualOperator.LowEnergy, eigenspace A e.val) =
    actualWindowSpace Γ hG (1 / 4) ⊔ ActualOperator.constants Γ
  apply le_antisymm
  · apply iSup_le
    intro e
    rcases eq_or_lt_of_le e.property.1 with he | he
    · rw [← he, ActualOperator.zero_eigenspace_eq_constants Γ hG]
      exact le_sup_right
    · exact (eigenspace_le_actualWindowSpace Γ hG (1 / 4) e he e.property.2.le).trans le_sup_left
  · apply sup_le
    · apply iSup_le
      intro e
      exact le_iSup (fun z : ActualOperator.LowEnergy => eigenspace A z.val) e.val
    · rw [← ActualOperator.zero_eigenspace_eq_constants Γ hG]
      exact le_iSup (fun z : ActualOperator.LowEnergy => eigenspace A z.val) ⟨0, by norm_num⟩

/-- The original real pointwise space includes every real small mode, with
the constant counted once. -/
abbrev fullSmallRealSpace [IsFiniteMeasure (ActualPDE.surfaceArea Γ)] :
    Submodule ℝ (ActualPDE.Surface Γ → ℝ) :=
  realPartSpace (rawWindow Γ hG (1 / 4))

theorem actual_fullSmallRealSpace_finrank_eq
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)] :
    Module.finrank ℝ (fullSmallRealSpace Γ hG) =
      1 + Module.finrank ℂ (actualWindowSpace Γ hG (1 / 4)) := by
  rw [fullSmallRealSpace, real_form_finrank _ (rawWindow_conjugate Γ hG (1 / 4)),
    rawWindow_finrank, Nat.add_comm]

theorem actual_full_small_point_measure_eq_real_finrank
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)] :
    pointSpectralMeasure A (Ico 0 (1 / 4)) = (Module.finrank ℝ (fullSmallRealSpace Γ hG) : ℝ≥0∞) := by
  rw [actual_fullSmallRealSpace_finrank_eq Γ hG,
    actual_full_small_point_measure_eq_one_add_finrank Γ hG (measure_lt_top (ActualPDE.surfaceArea Γ) univ).ne]

end WP.V5.Stage1.RegularizedHeat.ActualFullSmallSpectrum
