import Papers.WP.Proof.External.ActualEisensteinResidualCompleteness
import Papers.WP.Proof.Spectral.Cusps.EisensteinResidueMeasure

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.ActualEisensteinResidual
open Set Filter MeasureTheory WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.ResidualCompletenessCandidate
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open scoped UpperHalfPlane MatrixGroups _root_.Topology

variable (Γ:Subgroup SL(2,ℝ))[DiscreteTopology Γ][IsCancelSMul Γ ℍ]
    (C:Cusps.CuspAtlas Γ)
    (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (E:Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hE:EisensteinIdentification Γ C E)(hf:OrbitSurface.area Γ univ≠⊤)
    (hF:Cusps.FubiniRepresentativeTarget C)(hC:Cusps.CuspClosureIdentificationTarget C)

include hE hf hF hC in
/-- The actual same-eigenvalue subspaces agree, before taking dimensions. -/
lemma positive_residual_eigenspace_eq_actual_residues (e:ActualOperator.LowEnergy)(he:0<e.val) :
    Cusps.residualEigenspace C hG e.val=
      actualEisensteinResidueSpan Γ C E (residueParameter e):=by
  obtain ⟨hs0,hs1,hEnergy⟩:=residueParameter_properties e he
  have h:=EisensteinResidualClassical.completeness Γ C hG E hE hf hF hC
    (residueParameter e) hs0 hs1
  rwa [hEnergy] at h

include hE hf hF hC in
/-- Equality of WHOLE positive LowEnergy measures, including every actual
complex multiplicity. Neither zero nor the quarter endpoint is added. -/
theorem residualLowMeasure_eq_actual_eisenstein_residue_measure :
    Cusps.residualLowMeasure C hG=actualEisensteinResidueLowMeasure Γ C E:=by
  unfold Cusps.residualLowMeasure actualEisensteinResidueLowMeasure
  congr 1
  funext e
  split_ifs with he
  · rw [positive_residual_eigenspace_eq_actual_residues Γ C hG E hE hf hF hC e he]
  · rfl

end WP.V5.Stage1.ActualEisensteinResidual
