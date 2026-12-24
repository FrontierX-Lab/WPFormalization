import Papers.WP.Proof.Geometry.ActualOriginalLeafGenerators.Leaf
import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.Family

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.LeafGenerators
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.FirstExteriorArc WP.V5.Stage1.CutNeighborhood
variable (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)(l:SL2Lift (sourceDeck B.surface))
local instance selectedGeneratorDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance selectedGeneratorFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l

/-- Actual ambient deck translates have EXACTLY the same original physical
open image, not just the same type or numerical volume. -/
lemma sourceImage_deck (F:Finset (Classes.Primitive l.group)) (z:ℍ)
    (hz:z∈cutOpen l.group F)(δ:l.group) :
    sourceImage B hc l F (δ • z)=sourceImage B hc l F z := by
  change sourceIsometry B.surface hc l '' ambientComponentImage l.group F (δ • z)=
    sourceIsometry B.surface hc l '' ambientComponentImage l.group F z
  rw [ambient_component_image_deck l.group F z hz δ]

/-- Every selected ACTUAL component retains its original leaf index and
one exact chamber point. The full closed core and physical image are both
identified literally; no new completion or numeric tag field is introduced. -/
theorem selected_component_source_data (F:Finset (Classes.Primitive l.group))
    {k:ℕ}(z:Fin k→ℍ)(hz:∀i,z i∈cutOpen l.group F)
    (C:selectedComponents l.group F z) :
    ∃(i:Fin k)(w:ℍ)(_hw:w∈cutOpen l.group F),
      componentClosure l.group F C.val=pieceDomain l.group F w ∧
      sourceImage B hc l F w=sourceImage B hc l F (z i) := by
  obtain ⟨i,δ,he⟩:=C.property
  let w:ℍ:=δ • z i
  have hw:w∈cutOpen l.group F:=(cutOpen_invariant l.group F δ (z i)).mpr (hz i)
  have hC:C.val.val=cutComponent l.group F w:=he.trans (image_cutComponent l.group F δ (z i) (hz i))
  refine ⟨i,w,hw,?_,sourceImage_deck B hc l F (z i) (hz i) δ⟩
  change closure C.val.val=closure (cutComponent l.group F w)
  exact congrArg closure hC

end WP.V5.Stage1.LeafGenerators
