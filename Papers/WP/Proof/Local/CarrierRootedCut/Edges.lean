import Papers.WP.Proof.Local.CarrierRootedCut.Catalogue
import Papers.WP.Proof.Geometry.OriginalMarkedCut.Support
import Papers.WP.Proof.Local.SupportConjugation.Family

/-! Actual ordered native edges from an ORIGINAL finite source catalogue.
No weak multicurve topology or orbit predicate is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.CarrierRootedCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.PrimitiveTransport WP.V5.Stage1.OriginalMarkedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (l:SL2Lift (sourceDeck B.surface))
local instance edgeLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance edgeLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l

def nativeEdges (F:Finset B.curves.Primitive) : Fin F.card→Classes.Primitive l.group:=
  fun i=>primitiveEquiv B.surface hc B.curves l (finiteCatalogCurve B F i)

theorem nativeEdges_injective (F:Finset B.curves.Primitive) : Function.Injective (nativeEdges B hc l F) := by
  intro i j he
  apply F.equivFin.symm.injective
  apply Subtype.ext
  exact (primitiveEquiv B.surface hc B.curves l).injective he

theorem sourceCurve_nativeEdges (F:Finset B.curves.Primitive) (i:Fin F.card) :
    sourceCurve B hc l (nativeEdges B hc l F) i=finiteCatalogCurve B F i :=
  (primitiveEquiv B.surface hc B.curves l).symm_apply_apply _

theorem sourceCurve_range (F:Finset B.curves.Primitive) (gamma:B.curves.Primitive) :
    gamma∈F↔∃i,sourceCurve B hc l (nativeEdges B hc l F) i=gamma := by
  constructor
  · intro hg
    refine ⟨F.equivFin ⟨gamma,hg⟩,?_⟩
    rw [sourceCurve_nativeEdges]
    exact congrArg Subtype.val (F.equivFin.symm_apply_apply ⟨gamma,hg⟩)
  · rintro ⟨i,rfl⟩
    rw [sourceCurve_nativeEdges]
    exact (F.equivFin.symm i).property

theorem nativeEdges_simple (F:Finset B.curves.Primitive) (hs:∀c∈F,SimpleTrace B c) :
    ∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (nativeEdges B hc l F i)).axis)
      (Ico 0 (Classes.length l.group (nativeEdges B hc l F i))) := by
  intro i
  exact (primitiveEquiv_simpleTrace_iff B hc l _).mp (hs _ (F.equivFin.symm i).property)

theorem nativeEdges_disjoint (F:Finset B.curves.Primitive)
    (hd:∀c∈F,∀d∈F,c≠d→Disjoint (B.curves.trace c) (B.curves.trace d)) :
    ∀i j,i≠j→Disjoint (Classes.trace l.group (nativeEdges B hc l F i))
      (Classes.trace l.group (nativeEdges B hc l F j)) := by
  intro i j hij
  apply (primitiveEquiv_disjoint_iff B.surface hc B.curves l _ _).mpr
  apply hd _ (F.equivFin.symm i).property _ (F.equivFin.symm j).property
  intro he
  exact hij (F.equivFin.symm.injective (Subtype.ext he))

/-- Every original formal boundary slot has exactly one actual edge label;
repeated ambient shadows are collapsed only at the edge catalogue level. -/
theorem boundary_edge_labels (Q:IntrinsicPiece B) (i:Fin Q.model.boundaries) :
    ∃!e,sourceCurve B hc l (nativeEdges B hc l (WP.V5.CarrierCut.boundaryCatalogue B Q)) e=
      Q.primitiveProjection (Q.boundary.curve i) := by
  obtain ⟨e,he⟩:=(sourceCurve_range B hc l (WP.V5.CarrierCut.boundaryCatalogue B Q) _).mp
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  refine ⟨e,he,?_⟩
  intro f hf
  apply nativeEdges_injective B hc l _
  apply (primitiveEquiv B.surface hc B.curves l).symm.injective
  exact hf.trans he.symm

/-- Each actual edge is supplied by an original positive physical side. -/
theorem edge_boundary_label (Q:IntrinsicPiece B)
    (e:Fin (WP.V5.CarrierCut.boundaryCatalogue B Q).card) :
    ∃i:Fin Q.model.boundaries,Q.primitiveProjection (Q.boundary.curve i)=
      sourceCurve B hc l (nativeEdges B hc l (WP.V5.CarrierCut.boundaryCatalogue B Q)) e := by
  obtain ⟨i,_hi,he⟩:=Finset.mem_image.mp
    ((sourceCurve_range B hc l (WP.V5.CarrierCut.boundaryCatalogue B Q) _).mpr ⟨e,rfl⟩)
  exact ⟨i,he⟩
end WP.V5.CarrierRootedCut
