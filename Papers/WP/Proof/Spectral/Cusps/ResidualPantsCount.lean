import Papers.WP.Proof.Spectral.Cusps.EisensteinResidualIdentification

/-! The actual residual count of §14.4, with the open threshold and
all residual eigenspace dimensions on the same original surface. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving PartialSpectral
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.ResidualCompletenessCandidate WP.V5.Stage1.ActualEisensteinResidual

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (D : Cusps.CuspAtlas Γ) (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

/-- The original residual multiplicity in the OPEN interval `(0, e)`,
for thresholds below the bottom of the continuous spectrum. -/
def residualPantsCount (e : ℝ) : ℝ≥0∞ :=
  Cusps.residualLowMeasure D hG {x | x.val < e}

/-- The positive threshold and residual multiplicity both follow
from the literal point measure used in the definition. -/
theorem residualPantsCount_eq_sum (e : ℝ) :
    residualPantsCount Γ D hG e =
      ∑' x : ActualOperator.LowEnergy, if 0 < x.val ∧ x.val < e then
        extendedDimension (Cusps.residualEigenspace D hG x.val) else 0 := by
  have hB : MeasurableSet {x : ActualOperator.LowEnergy | x.val < e} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  rw [residualPantsCount, Cusps.residualLowMeasure, Measure.sum_apply _ hB]
  apply tsum_congr
  intro x
  by_cases hx : 0 < x.val
  · by_cases he : x.val < e
    · simp [hx, he, Measure.smul_apply, Measure.dirac_apply_of_mem
        (show x ∈ {y : ActualOperator.LowEnergy | y.val < e} from he)]
    · simp [hx, he, Measure.smul_apply, Measure.dirac_apply' _ hB]
  · simp [hx]

/-- On the original same cofinite source, the count is literally the
Eisenstein residue multiplicity on the same strict spectral interval. -/
theorem residualPantsCount_eq_actual_residue_count
    (E : Fin D.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hE : EisensteinIdentification Γ D E) (hA : OrbitSurface.area Γ univ ≠ ⊤)
    (hF : Cusps.FubiniRepresentativeTarget D) (hC : Cusps.CuspClosureIdentificationTarget D)
    (e : ℝ) :
    residualPantsCount Γ D hG e = actualEisensteinResidueLowMeasure Γ D E {x | x.val < e} := by
  unfold residualPantsCount
  rw [residualLowMeasure_eq_actual_eisenstein_residue_measure Γ D hG E hE hA hF hC]

end WP.V5.Spectral.ShortPantsResidual
