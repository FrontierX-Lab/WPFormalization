import Papers.WP.Proof.Local.FiniteCutCoreDictionary.SimpleCut
import Papers.WP.Proof.Local.FilledComponent.ComponentTopology

/-! The actual coherent-SL component is the SAME connected component of
the already defined PSL cut, before taking closure. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.CutCoreDictionary
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.CoreCover WP.V5.Local.FilledComponent
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.NativeQuotient
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface)) (F:Finset B.curves.Primitive)
local instance componentLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance componentLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (z:ℍ) (hz:z∈FiniteCut.cutOpen l.group (cutClasses B.surface hc B.curves l F))

/-- Deterministic actual component index at the SAME original H2 point. -/
def sourceVertex : Vertex (sourceGroup B.surface h) (sourceCutAxes B.surface B.curves h F) :=
  ConnectedComponents.mk ⟨z,sl_psl_cutOpen_eq B.surface hc B.curves h l F ▸ hz⟩

/-- Literal open-region equality, not equality of image/perimeter/genus tags. -/
theorem source_component_eq :
    FiniteCut.cutComponent l.group (cutClasses B.surface hc B.curves l F) z=
      componentRegion (sourceGroup B.surface h) (sourceCutAxes B.surface B.curves h F)
        (sourceVertex B hc h l F z hz) := by
  rw [FiniteCut.cutComponent,sl_psl_cutOpen_eq]
  exact (CutTree.componentRegion_eq_componentIn _ _ _
    ⟨z,sl_psl_cutOpen_eq B.surface hc B.curves h l F ▸ hz⟩ rfl).symm

/-- The two actual closed lift domains agree as SETS in H2. -/
theorem source_domain_eq :
    FiniteCut.pieceDomain l.group (cutClasses B.surface hc B.curves l F) z=
      componentClosure (sourceGroup B.surface h) (sourceCutAxes B.surface B.curves h F)
        (sourceVertex B hc h l F z hz) :=
  congrArg closure (source_component_eq B hc h l F z hz)
end WP.V5.CutCoreDictionary
