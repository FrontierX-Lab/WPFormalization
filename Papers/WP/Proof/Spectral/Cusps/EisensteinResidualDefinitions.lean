import Papers.WP.Proof.Spectral.RegularizedHeatSource.SelbergSourceProposal

/-! TYPE ONLY: an ordinary spectral/scattering dictionary for independent
Root review. No theorem, inhabitant, admission, statistical field or change to
the existing residual/cuspidal measures is supplied. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.ResidualCompletenessCandidate
open Set Filter MeasureTheory WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open scoped UpperHalfPlane MatrixGroups _root_.Topology

/-- The span of the SAME actual Eisenstein residues, defined by their actual
punctured complex limit as L2 classes, not supplied as arbitrary vectors. -/
def actualEisensteinResidueSpan
    (Γ:Subgroup SL(2,ℝ))[DiscreteTopology Γ][IsCancelSMul Γ ℍ]
    (C:Cusps.CuspAtlas Γ)(E:Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)(σ:ℝ) :
    Submodule ℂ (ActualOperator.H Γ):=
  Submodule.span ℂ {v|∃a:Fin C.count,∀ᵐx ∂ActualPDE.surfaceArea Γ,
    Tendsto (fun z:ℂ=>(z-(σ:ℂ))*E a z x) (𝓝[≠] (σ:ℂ)) (𝓝 (v x))}

/-- Narrow ordinary completeness candidate. The initial series and its
normalized continuation, actual full cusp atlas, actual L2 area/operator, and
normal zero-constant-term representation are all fixed. Positive lambda only:
sigma=1 and the constant zero mode are excluded; count=0 is permitted. -/
def sameActualEisensteinResidualCompleteness : Prop:=
  ∀(Γ:Subgroup SL(2,ℝ))[DiscreteTopology Γ][IsCancelSMul Γ ℍ]
    (C:Cusps.CuspAtlas Γ)
    (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (E:Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ),
    EisensteinIdentification Γ C E→OrbitSurface.area Γ univ≠⊤→
    Cusps.FubiniRepresentativeTarget C→Cusps.CuspClosureIdentificationTarget C→
    ∀σ:ℝ,1/2<σ→σ<1→
      Cusps.residualEigenspace C hG (σ*(1-σ))=actualEisensteinResidueSpan Γ C E σ

end WP.V5.Stage1.ResidualCompletenessCandidate
