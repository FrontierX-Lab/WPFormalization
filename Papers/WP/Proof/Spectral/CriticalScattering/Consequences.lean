import Papers.WP.Proof.External.ActualCriticalScattering
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.Threshold

/-! OWN empty-matrix completion of the precise classical scattering input,
and the SAME actual signed threshold consequence. -/
noncomputable section
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
namespace WP.V5.Stage1.RegularizedHeat.CriticalScattering
open Set MeasureTheory WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.CriticalScatteringProposal
open WP.V5.Stage1.RegularizedHeat.CriticalScatteringClassical

/-- The compact/zero-cusp case is proved algebraically, without claiming that
published nonuniform-lattice scattering theorems include it. -/
theorem actual_critical_scattering_zero
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hzero : C.count=0) : ClassicalActualCriticalScatteringTarget Γ C E := by
  intro _hE _hf
  let _ : IsEmpty (Fin C.count):=⟨fun i=>by have hi:=i.isLt;omega⟩
  constructor
  · intro r
    constructor
    · intro i
      exact isEmptyElim i
    · have he:scatteringMatrix Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I)=1:=Subsingleton.elim _ _
      rw [he]
      exact one_mem _
  · exact Subsingleton.elim _ _

/-- The original critical scattering result for all cusp counts. -/
theorem actual_critical_scattering
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ) :
    ClassicalActualCriticalScatteringTarget Γ C E := by
  by_cases hzero:C.count=0
  · exact actual_critical_scattering_zero Γ C E hzero
  · exact actual_critical_scattering_positive Γ C E (Nat.pos_of_ne_zero hzero)

/-- Reality and the precise negative threshold interval are OWN matrix
consequences on the SAME computed actual Phi. No bound is a source field. -/
theorem actual_threshold_atom_reality_and_bounds
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤) :
    (-(((C.count:ℂ)-(scatteringMatrix Γ C E (1/2)).trace)/4)).im=0 ∧
      -(C.count:ℝ)/2≤(-(((C.count:ℂ)-(scatteringMatrix Γ C E (1/2)).trace)/4)).re ∧
      (-(((C.count:ℂ)-(scatteringMatrix Γ C E (1/2)).trace)/4)).re≤0 := by
  have h:=(actual_critical_scattering Γ C E) hE hf
  have hU:scatteringMatrix Γ C E (1/2)∈Matrix.unitaryGroup (Fin C.count) ℂ:=by
    simpa only [Complex.ofReal_zero,zero_mul,add_zero] using (h.1 0).2
  exact WP.V5.Stage1.RegularizedVariation.actual_scattering_threshold_atom_bounds Γ C E hE hU h.2

end WP.V5.Stage1.RegularizedHeat.CriticalScattering
