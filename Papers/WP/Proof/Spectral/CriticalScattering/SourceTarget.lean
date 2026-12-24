import Papers.WP.Proof.Spectral.RegularizedHeatSource.SelbergSourceProposal
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! TYPE-ONLY, UNAPPROVED independent classical scattering proposal.
No theorem, sorry, inhabitant, instance or paper estimate is asserted. The
computed Phi uses the SAME actual E/width-one cusp atlas as the heat target.
The existing heat approval explicitly does NOT license this target. -/
noncomputable section
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
namespace WP.V5.Stage1.RegularizedHeat.CriticalScatteringProposal
open Set MeasureTheory WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal

/-- Minimal proposed normal critical-line scattering input. Reality of the
logarithmic derivative and the signed threshold coefficient are intended OWN
consequences, not extra fields. No phase/pole/count/limit is in the target. -/
def ClassicalActualCriticalScatteringTarget
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ) : Prop :=
  EisensteinIdentification Γ C E → OrbitSurface.area Γ univ≠⊤ →
    (∀r : ℝ,
      (∀i j,AnalyticAt ℂ (fun s=>scatteringMatrix Γ C E s i j)
        ((1/2 : ℂ)+(r : ℂ)*Complex.I)) ∧
      scatteringMatrix Γ C E ((1/2 : ℂ)+(r : ℂ)*Complex.I)∈
        Matrix.unitaryGroup (Fin C.count) ℂ) ∧
    scatteringMatrix Γ C E (1/2)*scatteringMatrix Γ C E (1/2)=1

end WP.V5.Stage1.RegularizedHeat.CriticalScatteringProposal
