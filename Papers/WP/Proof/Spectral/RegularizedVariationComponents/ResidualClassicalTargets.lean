import Papers.WP.Proof.Spectral.RegularizedVariationComponents.ResidualSourceTarget
import Papers.WP.Proof.Spectral.V5ActualLaplacian
import Papers.WP.Proof.Geometry.ActualCompleteFiniteType

/-! TYPE ONLY. Proposed ordinary inputs, pending Root review. No axiom,
sorry, inhabitant, pole-count bound or paper variation bound is introduced.
The residue producer uses the actual Eisenstein functions and the actual
L2 surface carrier, rather than a freely supplied residue-rank inequality. -/
noncomputable section
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane Topology ENNReal
namespace WP.V5.Stage1.RegularizedHeat.ResidualClassicalProposal
open Set Filter MeasureTheory WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal

/-- The residue classes of the actual E are genuine eigensections for the
same closed Laplacian. The matrix residue is their Hilbert Gram matrix;
Mathlib's complex inner product is linear in the second argument. The
finite-dimensional basis and pole-order bound are OWN consequences, not
parts of this proposal. At non-poles the residues are zero. -/
def ClassicalActualResidueGramTarget
    (Γ : Subgroup SL(2, ℝ)) [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) : Prop :=
  EisensteinIdentification Γ C E → OrbitSurface.area Γ univ ≠ ⊤ →
    ∀ σ : ℝ, 1 / 2 < σ → σ ≤ 1 →
      ∃ (w : Fin C.count → ActualOperator.H Γ)
        (R : Matrix (Fin C.count) (Fin C.count) ℂ)
        (Hreg : ℂ → Matrix (Fin C.count) (Fin C.count) ℂ),
        (∀ a, w a ∈ PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG)
          (σ * (1 - σ))) ∧
        (∀ a, ∀ᵐ x ∂ActualPDE.surfaceArea Γ,
          Tendsto (fun z : ℂ => (z - (σ : ℂ)) * E a z x) (𝓝[≠] (σ : ℂ))
            (𝓝 (w a x))) ∧
        (∀ a b, R a b = inner ℂ (w b) (w a)) ∧
        (∀ a b, AnalyticAt ℂ (fun z => Hreg z a b) (σ : ℂ)) ∧
        scatteringMatrix Γ C E =ᶠ[𝓝[≠] (σ : ℂ)]
          (fun z => Hreg z + (z - (σ : ℂ))⁻¹ • R)

/-- The ordinary Otal--Rosas finite-area all-small-spectrum estimate.
This is the FULL actual point
measure [0,1/4), including zero, residual and cuspidal modes. It is not a
cuspidal-only estimate and is not the desired residual M-count or V.12.
The integer is constructed from the actual core-pair topology, with a proved
whole-surface finite-type homeomorphism. No arbitrary genus decoder or
area-equality field is supplied. The area form is an OWN consequence of
the existing actual geometric Gauss--Bonnet theorem. -/
def ClassicalActualSmallSpectrumTopologicalTarget
    (Γ : Subgroup SL(2, ℝ)) [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) : Prop :=
  ∀ hf : OrbitSurface.area Γ univ ≠ ⊤,
    PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG) (Ico 0 (1 / 4)) ≤
      (CompleteFiniteType.negativeEuler Γ hf : ℝ≥0∞)

end WP.V5.Stage1.RegularizedHeat.ResidualClassicalProposal
