import Papers.WP.Proof.Spectral.ActualQuotientPDE

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.C2EigenfunctionProposal
open WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups

/-- Uninhabited TYPE-only proposal for standard LOCAL elliptic regularity.
No WP law, spectrum, eigenvalue list, area bound, model, gap or graph identity.
The zero extension is asserted smooth ONLY inside H2, with explicit C-infinity. -/
def ActualC2EigenfunctionSmoothTarget : Prop :=
  ∀ (Γ:Subgroup SL(2,ℝ)) [_hDisc:DiscreteTopology Γ] [_hFree:IsCancelSMul Γ ℍ]
    (ell:ℝ)(f:ActualPDE.Surface Γ→ℂ),
    ContDiffOn ℝ (2:ℕ∞) (ActualPDE.zeroExtendedLift Γ f) ActualPDE.upperHalfPlaneSet →
    (∀z:ℍ,ActualPDE.positiveHyperbolicExpression Γ f z=
      (ell:ℂ)*f (WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ z)) →
    ContDiffOn ℝ (⊤:ℕ∞) (ActualPDE.zeroExtendedLift Γ f) ActualPDE.upperHalfPlaneSet

end WP.V5.Stage1.C2EigenfunctionProposal
