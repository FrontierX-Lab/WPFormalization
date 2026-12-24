import Papers.WP.Proof.Spectral.OriginalWeakForm.WeakEnergyLeDual
import Papers.WP.Proof.Spectral.OriginalWeakForm.DualEnergyLeWeak

/-! The original complete quotient dual form equals the original physical
weak gradient energy, with both sides interpreted as extended energies. -/

noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.OriginalWeakForm

open WP.V5.Task2.CriticalMoving ActualOperator
open WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- Original actual form dictionary with its exact graph and measure. -/
theorem actualFormDictionary (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hG : PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ)) : ActualFormDictionary Γ hG := by
  intro u hu
  exact le_antisymm (dualEnergy_le_weakEnergy Γ hG u hu) (weakEnergy_le_dualEnergy Γ hG u hu)

end WP.V5.Spectral.OriginalWeakForm
