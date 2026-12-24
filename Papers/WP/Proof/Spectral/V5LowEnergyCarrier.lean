import Papers.WP.Proof.Spectral.V5ActualLaplacian

/-! The exact ambient energy interval used for the fixed low-spectrum process.
Zero belongs to the carrier and has weight zero for every actual surface.
This does not preclude a zero atom in a limiting measure. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.ActualOperator
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open PartialSpectral

abbrev LowEnergy := {lam : ℝ // lam ∈ Ico (0 : ℝ) (1 / 4)}

/-- The same actual full-multiplicity low spectrum on [0,1/4), with zero deleted
by its weight rather than by changing the ambient state space. -/
def lowEnergyMeasure (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hG : GraphSingleValued (closedDifferentialGraph Γ)) :
    Measure LowEnergy :=
  Measure.sum fun lam : LowEnergy =>
    if 0 < lam.val then
      PartialSpectral.multiplicity (laplacian Γ hG) lam.val • Measure.dirac lam
    else 0

end WP.V5.Task2.CriticalMoving.ActualOperator
