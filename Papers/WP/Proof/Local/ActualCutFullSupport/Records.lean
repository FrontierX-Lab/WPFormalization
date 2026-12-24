import Papers.WP.Proof.Local.ActualCutFullSupport.Fibre
import Papers.WP.Proof.Local.CarrierRootedCut.Source
import Papers.WP.Proof.Local.ActualCutComponentFamily.Components

/-! Normal actual rooted records with complete deduplicated cutting
catalogue. All-edge-star supplies the missing reverse catalogue equality;
this is not inferred for arbitrary cuts with unrelated outside edges. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.CutFullSupport
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.V5.Local.SupportConjugation
open WP.V5.CarrierRootedCut WP.V5.CarrierCut WP.V5.Stage1.OriginalMarkedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (l:SL2Lift (sourceDeck B.surface))
local instance recordLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance recordLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (F:Finset B.curves.Primitive) (hs:∀c∈F,SimpleTrace B c)
  (hd:∀c∈F,∀d∈F,c≠d→Disjoint (B.curves.trace c) (B.curves.trace d))
  {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
local notation "κ"=>nativeEdges B hc l F
local notation "hi"=>nativeEdges_injective B hc l F
local notation "hS"=>nativeEdges_simple B hc l F hs
local notation "hD"=>nativeEdges_disjoint B hc l F hd

def recordDescriptor := cutData B hc l κ hi hS hD beta

def recordPiece (c:Fin (recordDescriptor B hc l F hs hd beta).components) : IntrinsicPiece B:=
  pieceAt B hc l κ hi hS hD beta c

def recordCode (c:Fin (recordDescriptor B hc l F hs hd beta).components) : RootedCutCode B hc l:=
  ⟨F,(sourceComponentIndex B hc l κ hi hS hD beta).symm c⟩

def recordSurface (c:Fin (recordDescriptor B hc l F hs hd beta).components) : QuotientSurface.{0}:=
  WP.V5.CutComponentFamily.componentNativeSurface B hc l κ hi hS hD beta c

theorem record_code_image (c:Fin (recordDescriptor B hc l F hs hd beta).components) :
    codeImage B hc l (recordCode B hc l F hs hd beta c)=
      (recordPiece B hc l F hs hd beta c).point '' intrinsicInterior (recordPiece B hc l F hs hd beta c).model:=
  codeImage_component B hc l F hs hd beta c

theorem record_catalogue (c:Fin (recordDescriptor B hc l F hs hd beta).components)
    (hstar:∀e:Fin F.card,∃b:Fin 2,(recordDescriptor B hc l F hs hd beta).edgeVertex (e,b)=c) :
    boundaryCatalogue B (recordPiece B hc l F hs hd beta c)=F:=by
  ext gamma
  constructor
  · intro hg
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp hg
    apply (sourceCurve_range B hc l F gamma).mpr
    refine ⟨(halfSideEquiv B hc l κ hi hS hD beta c j).val.1,?_⟩
    exact (boundary_eq B hc l κ hi hS hD beta c j).symm.trans hj
  · intro hg
    obtain ⟨e,he⟩:=(sourceCurve_range B hc l F gamma).mp hg
    obtain ⟨b,hb⟩:=hstar e
    let q:{p:Fin F.card×Fin 2//(recordDescriptor B hc l F hs hd beta).edgeVertex p=c}:=⟨(e,b),hb⟩
    let j:Fin (recordPiece B hc l F hs hd beta c).model.boundaries:=
      (halfSideEquiv B hc l κ hi hS hD beta c).symm q
    have hq:halfSideEquiv B hc l κ hi hS hD beta c j=q:=Equiv.apply_symm_apply _ q
    have hj:(recordPiece B hc l F hs hd beta c).primitiveProjection
        ((recordPiece B hc l F hs hd beta c).boundary.curve j)=sourceCurve B hc l κ e:=by
      have h:=boundary_eq B hc l κ hi hS hD beta c j
      rw [hq] at h
      exact h
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ j,hj.trans he⟩

theorem record_piece_native_image (c:Fin (recordDescriptor B hc l F hs hd beta).components) :
    (recordPiece B hc l F hs hd beta c).point '' intrinsicInterior (recordPiece B hc l F hs hd beta c).model=
      actualImage B l (FiniteCut.MarkedCut.orderedCut l.group κ)
        (WP.V5.CutComponentFamily.componentPoint B hc l κ hi hS hD beta c):=by
  exact originalPiece_image B hc l (FiniteCut.MarkedCut.orderedCut l.group κ)
    (FiniteCut.MarkedCut.orderedCut_simple l.group κ hS)
    (FiniteCut.MarkedCut.orderedCut_disjoint l.group κ hD)
    (WP.V5.CutComponentFamily.componentPoint B hc l κ hi hS hD beta c)
    (FiniteCut.GlobalFactory.lift_mem l.group _ _)
end WP.V5.CutFullSupport
