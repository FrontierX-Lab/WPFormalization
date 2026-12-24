import Papers.WP.Proof.Local.ActualWindowRecords.OverRecord

/-! Full actual piece equality under edge enumeration, and the genuine
all-edge-star condition. Equal open images alone are never used as an
isometry premise. The actual cut set and component are transported. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.WindowRecords
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WordLines
open WP.V5.Local.SupportConjugation WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CarrierCut
open WP.V5.CutComponentFamily WP.V5.CutSupport WP.V5.CutFullSupport
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (l:SL2Lift (sourceDeck B.surface))
local instance pieceDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance pieceFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
local notation "HF"=>source_lift_finite_area B.surface hc l
variable {k n:ℕ} (kappa:Fin k→Classes.Primitive l.group) (hi:Function.Injective kappa)
  (hs:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
    (Ico 0 (Classes.length l.group (kappa i))))
  (hd:∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))
  (beta:Fin n≃ParabolicCuspClass l.group)

/-- Pure actual finite-cut family before any finite edge enumeration. -/
def geometricPiece (F:Finset (Classes.Primitive l.group))
    (fs:∀c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (fd:∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (v:GlobalFactory.Components l.group F) : IntrinsicPiece B :=
  WP.V5.Stage1.IntrinsicULift.sourcePiece B hc l (GlobalFactory.piece l.group F HF fs fd v)

theorem pieceAt_at_geometric (v:GlobalFactory.Components l.group (MarkedCut.orderedCut l.group kappa)) :
    pieceAt B hc l kappa hi hs hd beta (geometricComponentIndex B hc l kappa hi hs hd beta v)=
      geometricPiece B hc l _ (MarkedCut.orderedCut_simple l.group kappa hs)
        (MarkedCut.orderedCut_disjoint l.group kappa hd) v := by
  let a:=MarkedCut.componentEquiv l.group kappa hi hs hd HF beta
  let f:=fun w:GlobalFactory.Components l.group (MarkedCut.orderedCut l.group kappa)=>
    WP.V5.Stage1.IntrinsicULift.sourcePiece B hc l
      (GlobalFactory.piece l.group (MarkedCut.orderedCut l.group kappa) HF
        (MarkedCut.orderedCut_simple l.group kappa hs) (MarkedCut.orderedCut_disjoint l.group kappa hd) w)
  exact congrArg f (a.symm_apply_apply v)

theorem geometricPiece_cast (F K:Finset (Classes.Primitive l.group)) (he:F=K)
    (fs:∀c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (fd:∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (ks:∀c∈K,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (kd:∀c∈K,∀d∈K,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (v:GlobalFactory.Components l.group F) :
    geometricPiece B hc l F fs fd v=geometricPiece B hc l K ks kd (nativeComponentCast B l F K he v) := by
  subst K
  rfl

/-- A genuine cut root sees every cut edge exactly when its physical
boundary image catalogue is the ENTIRE actual cut catalogue. Both sides
of a loop are retained by halfSideEquiv throughout this proof. -/
theorem all_incident_iff_catalogue
    (c:Fin (cutData B hc l kappa hi hs hd beta).components) :
    (∀e:Fin k,∃b:Fin 2,(cutData B hc l kappa hi hs hd beta).edgeVertex (e,b)=c) ↔
      boundaryCatalogue B (pieceAt B hc l kappa hi hs hd beta c)=
        Finset.univ.image (sourceCurve B hc l kappa) := by
  constructor
  · intro hstar
    ext gamma
    constructor
    · intro hg
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hg
      refine Finset.mem_image.mpr ⟨(halfSideEquiv B hc l kappa hi hs hd beta c j).val.1,Finset.mem_univ _,?_⟩
      exact (boundary_eq B hc l kappa hi hs hd beta c j).symm
    · intro hg
      obtain ⟨e,_,he⟩:=Finset.mem_image.mp hg
      obtain ⟨b,hb⟩:=hstar e
      let p:{p:Fin k×Fin 2//(cutData B hc l kappa hi hs hd beta).edgeVertex p=c}:=⟨(e,b),hb⟩
      let j:Fin (pieceAt B hc l kappa hi hs hd beta c).model.boundaries:=
        (halfSideEquiv B hc l kappa hi hs hd beta c).symm p
      have hp:halfSideEquiv B hc l kappa hi hs hd beta c j=p:=Equiv.apply_symm_apply _ _
      have hj:=boundary_eq B hc l kappa hi hs hd beta c j
      rw [hp] at hj
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj.trans he⟩
  · intro hcat e
    have hg:sourceCurve B hc l kappa e∈boundaryCatalogue B (pieceAt B hc l kappa hi hs hd beta c):=by
      rw [hcat]
      exact Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp hg
    let p:=halfSideEquiv B hc l kappa hi hs hd beta c j
    have he:p.val.1=e:=by
      apply hi
      apply (primitiveEquiv B.surface hc B.curves l).symm.injective
      exact (boundary_eq B hc l kappa hi hs hd beta c j).symm.trans hj
    refine ⟨p.val.2,?_⟩
    have hp:=p.property
    rw [←he]
    exact hp

end WP.V5.WindowRecords
