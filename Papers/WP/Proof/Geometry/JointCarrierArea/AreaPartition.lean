import Papers.WP.Proof.Geometry.JointCarrierArea.GraphArea
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.MeasureTheory.Measure.NullMeasurable

noncomputable section
set_option autoImplicit false
universe u v
open scoped Topology
namespace WP.V5.Stage1.JointCarrierArea
open Set MeasureTheory _root_.Topology

/-- Literal connected regions of an actual open subset. This is only the
ordinary quotient-component set, with no shape, length or budget field. -/
def openComponentRegion {X : Type u} [TopologicalSpace X] (U : Set X)
    (c : ConnectedComponents U) : Set X :=
  Subtype.val '' ((ConnectedComponents.mk : U → ConnectedComponents U) ⁻¹' {c})

/-- Countable additivity on the ACTUAL open connected regions. All shape and
isoperimetric obligations remain separate; no finite-regions assertion. -/
theorem open_area_eq_tsum_components {X : Type u} [TopologicalSpace X]
    [LocallyConnectedSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (mu : Measure X) (U : Set X) (hU : IsOpen U) :
    mu U = ∑' c : ConnectedComponents U, mu (openComponentRegion U c) := by
  classical
  let _ : LocallyConnectedSpace U := hU.locallyConnectedSpace
  let _ : SecondCountableTopology (ConnectedComponents U) :=
    (show IsOpenQuotientMap (ConnectedComponents.mk : U → ConnectedComponents U) from
      ⟨ConnectedComponents.surjective_coe, ConnectedComponents.continuous_coe,
        fun _ _ => isOpen_discrete _⟩).secondCountableTopology
  let _ : Countable (ConnectedComponents U) := countable_of_Lindelof_of_discrete
  have ho (c : ConnectedComponents U) : IsOpen (openComponentRegion U c) :=
    hU.isOpenEmbedding_subtypeVal.isOpenMap _
      ((isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe)
  have hd : Pairwise (fun c d => Disjoint (openComponentRegion U c) (openComponentRegion U d)) := by
    intro c d hcd
    rw [Set.disjoint_left]
    rintro p ⟨x,hx,hxp⟩ ⟨y,hy,hyp⟩
    have he : x = y := Subtype.ext (hxp.trans hyp.symm)
    have hx' : ConnectedComponents.mk x = c := hx
    have hy' : ConnectedComponents.mk y = d := hy
    exact hcd (hx'.symm.trans ((congrArg ConnectedComponents.mk he).trans hy'))
  have hu : (⋃ c : ConnectedComponents U, openComponentRegion U c) = U := by
    ext p
    constructor
    · rintro hp
      obtain ⟨c,x,hx,rfl⟩ := mem_iUnion.mp hp
      exact x.property
    · intro hp
      exact mem_iUnion.mpr ⟨ConnectedComponents.mk ⟨p,hp⟩,⟨⟨p,hp⟩,rfl,rfl⟩⟩
  calc
    mu U = mu (⋃ c : ConnectedComponents U, openComponentRegion U c) := congrArg mu hu.symm
    _ = _ := measure_iUnion hd (fun c => (ho c).measurableSet)

end WP.V5.Stage1.JointCarrierArea
