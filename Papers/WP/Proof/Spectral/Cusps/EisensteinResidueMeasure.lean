import Papers.WP.Proof.Spectral.Cusps.EisensteinResidualDefinitions

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.ActualEisensteinResidual
open Set Filter MeasureTheory WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.ResidualCompletenessCandidate
open scoped UpperHalfPlane MatrixGroups _root_.Topology

/-- The positive root on the physical sheet. The zero atom is deleted in the
measure definition, so the sigma=1 constant is never introduced. -/
def residueParameter (e:ActualOperator.LowEnergy):ℝ:=1/2+Real.sqrt (1/4-e.val)

lemma residueParameter_properties (e:ActualOperator.LowEnergy)(he:0<e.val) :
    1/2<residueParameter e ∧ residueParameter e<1 ∧
      residueParameter e*(1-residueParameter e)=e.val:=by
  have hd:0<1/4-e.val:=sub_pos.mpr e.property.2
  have hs:0<Real.sqrt (1/4-e.val):=Real.sqrt_pos.mpr hd
  have hsq:=Real.sq_sqrt hd.le
  dsimp [residueParameter]
  constructor
  · linarith
  constructor <;> nlinarith

/-- Literal positive low-energy spectral measure of the actual Eisenstein
residue spans, with full extended complex multiplicity. -/
def actualEisensteinResidueLowMeasure
    (Γ:Subgroup SL(2,ℝ))[DiscreteTopology Γ][IsCancelSMul Γ ℍ]
    (C:Cusps.CuspAtlas Γ)(E:Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ) :
    Measure ActualOperator.LowEnergy:=
  Measure.sum fun e:ActualOperator.LowEnergy=>if 0<e.val then
    PartialSpectral.extendedDimension (actualEisensteinResidueSpan Γ C E (residueParameter e)) •
      Measure.dirac e else 0

end WP.V5.Stage1.ActualEisensteinResidual
