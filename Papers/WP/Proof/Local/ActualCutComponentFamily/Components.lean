import Papers.WP.Proof.Local.ActualCutComponentFamily.Marked
import Papers.WP.Proof.Geometry.OriginalMarkedCut.SourceSlots
import Papers.WP.Proof.Local.ActualSignedFibre.WP

/-! Pointwise source coordinates of EVERY actual original cut component.
A dependent finite family is chosen before any observable or tuple test. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uB vB
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.CutComponentFamily
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.CoreMarking
open WP.V5.ActualCutFibre WP.V5.CutCoreDictionary WP.V5.NativeCoordinates
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open WP.Geometry.HyperbolicCusps
variable {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hcA:CompleteAmbient A} {B0:SourceBundle A hcA}
  (W0:ClassicalWPSource B0) (Slices:ClassicalBorderedSlices W0)
  (B:BorderedGeometry.{uB,vB}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance familyLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance familyLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {k n:ℕ} (κ:Fin k→Classes.Primitive l.group) (hi:Function.Injective κ)
  (hs:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd:∀i j,i≠j→Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (beta:Fin n≃ParabolicCuspClass l.group)

def componentPoint (c:Fin (cutData B hc l κ hi hs hd beta).components) : ℍ:=
  GlobalFactory.lift l.group (MarkedCut.orderedCut l.group κ)
    ((MarkedCut.componentEquiv l.group κ hi hs hd (source_lift_finite_area B.surface hc l) beta).symm c)

def componentGroup (c:Fin (cutData B hc l κ hi hs hd beta).components) : SurfaceGroup:=
  cutSurface (sourceGroup B.surface h) l (MarkedCut.orderedCut l.group κ)
    (componentPoint B hc l κ hi hs hd beta c)

/-- Literal native factory BEFORE the original-source universe lift. -/
def componentNativeSurface (c:Fin (cutData B hc l κ hi hs hd beta).components) : QuotientSurface.{0}:=
  finiteCutQuotientSurface l.group (source_lift_finite_area B.surface hc l)
    (MarkedCut.orderedCut l.group κ) (MarkedCut.orderedCut_simple l.group κ hs)
    (MarkedCut.orderedCut_disjoint l.group κ hd) (componentPoint B hc l κ hi hs hd beta c)
    (GlobalFactory.lift_mem l.group _ _)

/-- Complete original physical cusp system of this SAME component. -/
def componentCusps (c:Fin (cutData B hc l κ hi hs hd beta).components) :
    PeripheralSystem (componentGroup B hc h l κ hi hs hd beta c)
      (pieceAt B hc l κ hi hs hd beta c).model.cusps := by
  let F:=MarkedCut.orderedCut l.group κ
  let hS:=MarkedCut.orderedCut_simple l.group κ hs
  let hD:=MarkedCut.orderedCut_disjoint l.group κ hd
  let v:=(MarkedCut.componentEquiv l.group κ hi hs hd (source_lift_finite_area B.surface hc l) beta).symm c
  let z:=GlobalFactory.lift l.group F v
  let lH:=componentLift B h l F z
  letI : DiscreteTopology lH.group:=inferInstanceAs (DiscreteTopology (pieceGroup l.group F z))
  letI : IsCancelSMul lH.group ℍ:=inferInstanceAs (IsCancelSMul (pieceGroup l.group F z) ℍ)
  exact nativePeripheral _ lH
    (GlobalFactory.intrinsicCuspIndex l.group F hS hD (source_lift_finite_area B.surface hc l) v)

/-- Complete original physical boundary system of this SAME component. -/
def componentBoundaries (c:Fin (cutData B hc l κ hi hs hd beta).components) :
    BoundarySystem (componentGroup B hc h l κ hi hs hd beta c)
      (pieceAt B hc l κ hi hs hd beta c).model.boundaries :=
  nativeBoundary B hc h l (MarkedCut.orderedCut l.group κ)
    (MarkedCut.orderedCut_simple l.group κ hs) (MarkedCut.orderedCut_disjoint l.group κ hd)
    (componentPoint B hc l κ hi hs hd beta c)
    (GlobalFactory.lift_mem l.group _ _)

/-- Full original D order: the source reference remains W0's SAME reference.
The fixed old ordinary marking and genuine native core coordinates are outputs. -/
theorem exists_component_source_point
    (c:Fin (cutData B hc l κ hi hs hd beta).components) :
    let D:=cutData B hc l κ hi hs hd beta
    let Q:=pieceAt B hc l κ hi hs hd beta c
    let st:=cut_stable B hc l κ hi hs hd beta c
    let Src:=W0.typeData (D.genus c) (D.boundaryCount c) st
    let L:=D.boundaryLengths (sourceEdgeLengths B hc l κ) c
    ∃(M:CoreMarking Src.reference (componentGroup B hc h l κ hi hs hd beta c)
        (WP.V5.Local.CuspLabels.reindexPeripheral Src.referencePeripheral (sourceSlotEquiv B hc l κ hi hs hd beta c))
        (componentCusps B hc h l κ hi hs hd beta c) (componentBoundaries B hc h l κ hi hs hd beta c))
      (rho:MarkedRepresentation Src.referencePeripheral L)
      (_C0:CoreCoordinateRealization (componentNativeSurface B hc l κ hi hs hd beta c) (markedImage rho))
      (_C:CoreCoordinateRealization Q.model.surface (markedImage rho))
      (Y:G.Moduli (D.genus c) (D.boundaryCount c) L),
      rho.val=M.representation ∧ markedImage rho=componentGroup B hc h l κ hi hs hd beta c ∧
      (Slices.typeSource (D.genus c) (D.boundaryCount c) st).toOriginal L
        (sourceBoundaryVector_nonnegative B hc l κ hi hs hd beta c) (toModuli rho)=Y := by
  dsimp only
  let F:=MarkedCut.orderedCut l.group κ
  let hS:=MarkedCut.orderedCut_simple l.group κ hs
  let hD:=MarkedCut.orderedCut_disjoint l.group κ hd
  let v:=(MarkedCut.componentEquiv l.group κ hi hs hd (source_lift_finite_area B.surface hc l) beta).symm c
  let z:=GlobalFactory.lift l.group F v
  let hz:=GlobalFactory.lift_mem l.group F v
  let D:=cutData B hc l κ hi hs hd beta
  let Q:=pieceAt B hc l κ hi hs hd beta c
  let st:=cut_stable B hc l κ hi hs hd beta c
  let Src:=W0.typeData (D.genus c) (D.boundaryCount c) st
  let L:=D.boundaryLengths (sourceEdgeLengths B hc l κ) c
  let e:=sourceSlotEquiv B hc l κ hi hs hd beta c
  have he:L∘e=Fin.append (fun _=>0) (nativeBoundary B hc h l F hS hD z hz).lengths:=by
    rw [sourceSlotEquiv_lengths B hc l κ hi hs hd beta c]
    apply congrArg (Fin.append (fun _=>0))
    funext j
    exact (nativeBoundary_lengths B hc h l F hS hD z hz j).symm
  obtain ⟨M,rho,C,hRho,hImage⟩:=exists_native_labelled_marked_point B hc h l F hS hD z hz
    (GlobalFactory.intrinsicCuspIndex l.group F hS hD (source_lift_finite_area B.surface hc l) v)
    Src.reference Src.referencePeripheral Src.pants e L he
  have CQ:CoreCoordinateRealization Q.model.surface (markedImage rho):=liftCoreCoordinates C
  exact ⟨M,rho,C,CQ,_,hRho,hImage,rfl⟩
end WP.V5.CutComponentFamily
