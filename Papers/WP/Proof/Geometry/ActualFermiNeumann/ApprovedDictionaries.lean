import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.NeumannEnergyTarget
import Papers.WP.Proof.Spectral.OriginalWeakForm.OriginalActualFormDictionary
import Papers.WP.Proof.Spectral.OriginalNeumannForm.ActualNeumannRealization

/-!
Exactly two independently sourced ordinary analytic dictionaries, approved by
Root in reviews/actual-fermi-neumann-dictionaries/approval.json (3913182a...).

The first identifies the fixed complete quotient's differential-operator dual
form with the literal weak-coordinate energy (BMS, Lemma 8.12/Proposition 8.13;
Kato VI.2.1/VI.2.23, with the actual quotient/area identification).
The second is the Neumann realization of that same weak form on a complete
smooth geodesic-boundary quotient (Bianchi--Güneysu--Setti, Theorems 1.4/2.1;
the actual weak-coordinate and hyperbolic-area identifications are included in
the original ordinary dictionary).

Neither leaf includes a trace/gluing, minmax, star comparison or gap estimate.
-/

noncomputable section

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar.ApprovedClassical

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open ClassicalTargets

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The dual form on the complete quotient is the original weak-gradient energy. -/
theorem actual_form_dictionary
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) :
    ActualFormDictionary Γ hG :=
  WP.V5.Spectral.OriginalWeakForm.actualFormDictionary Γ hG

/-- The actual nonnegative Neumann operator represents the original domain weak energy. -/
theorem neumann_realization (C : Set ℍ) (hI : (interior C).Nonempty) :
    NeumannRealizationTarget Γ C hI :=
  WP.V5.Spectral.OriginalNeumannForm.actualNeumannRealization Γ C hI

end WP.V5.Stage1.FermiCollar.ApprovedClassical
