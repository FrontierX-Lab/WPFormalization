import Papers.WP.Proof.RandomGeometry.V5BCNative.CodeCoordinates.Group
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySidePriorProposal.Representation
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteUniformRootMark.AreaDictionary

/-! The original selected vertex address depends on the actual shape/index,
not its continuous coordinates. The original area point is retained. -/
noncomputable section
open scoped UpperHalfPlane
namespace WP.V5.Brownian.BC.FiniteMarkedBorel
open MeasureTheory Common VertexRoot FiniteUniformRootMark FiniteAnySidePriorProposal
open WP.V5.Brownian.BC.Geometry CyclicReroot CodeCoordinates

def indexAddress (s : Shape) (i : Index s) : Option (List Bool) :=
  Sum.elim (fun _ => none) (fun j => some (nodeAddress s j)) (vertexPartitionEquiv s i)

theorem finiteMarkedVertex_address (q : MarkedCode) :
    (finiteMarkedVertex q).val = indexAddress q.1 q.2.2.1 := by
  unfold finiteMarkedVertex indexEquiv indexAddress
  change (vertexIndexToAddress (forgetMark q) (vertexPartitionEquiv q.1 q.2.2.1)).val = _
  cases vertexPartitionEquiv q.1 q.2.2.1 <;> rfl

@[fun_prop] theorem measurable_markedAddress :
    Measurable (fun q : MarkedCode => (finiteMarkedVertex q).val) := by
  simp_rw [finiteMarkedVertex_address]
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  have hi : Measurable (fun m : Mark s => indexAddress s m.1) := by
    apply WP.V5.BC.measurable_sigma_sections
    intro i
    change Measurable (fun _ : Fin (indexDegree i) × Triangle => indexAddress s i)
    exact measurable_const
  exact hi.comp measurable_snd

@[fun_prop] theorem measurable_markedPoint :
    Measurable (fun q : MarkedCode => q.2.2.2.2.val) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  have hm : Measurable (fun m : Mark s => m.2.2.val) := by
    apply WP.V5.BC.measurable_sigma_sections
    intro i
    exact measurable_subtype_coe.comp measurable_snd
  exact hm.comp measurable_snd

end WP.V5.Brownian.BC.FiniteMarkedBorel
