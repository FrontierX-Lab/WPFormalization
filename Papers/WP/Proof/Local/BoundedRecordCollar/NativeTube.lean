import Papers.WP.Proof.Local.BoundedRecordCollar.Budgets
import Papers.WP.Proof.Local.TwoRootUnfold.TubeArea
import Papers.WP.Proof.Local.ActualNativeCutFibre.Effective

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.BoundedRecord
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.JointSupport
open WP.V5.Local.FiberLocalization WP.V5.Local.CoreMarking
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily WP.V5.ActualCutFibre
open WP.V5.ActualSupportFunctor WP.V5.CutCoreDictionary WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) (h : DeckRegularity B.surface)

/-- The preassigned record's actual complete source group, actual native
core domain and its full physical area/perimeter are coupled by the literal
finite-cut tube theorem. Matrix signs/periods and the universe lift are kept. -/
theorem actual_record_tube_area (q : StarRecord B hc l beta) :
    let S:=recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root
    let Q:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
    let Gamma:=(starGroup B hc l beta h q).val
    ∃hDeck : sourceDeck S=Gamma.val.group,
      ∀rho : ℝ,0≤rho →
      area Gamma (coreNeighborhood Gamma S.domain (source_core_invariant S Gamma hDeck) rho)=
        Q.model.surface.area univ+ENNReal.ofReal (boundaryLength Q.boundary*Real.sinh rho) := by
  let kappa:=nativeEdges B hc l q.catalogue
  let hi:=nativeEdges_injective B hc l q.catalogue
  let hS:=nativeEdges_simple B hc l q.catalogue q.simple
  let hD:=nativeEdges_disjoint B hc l q.catalogue q.disjoint
  let F:=MarkedCut.orderedCut l.group kappa
  let hSF:=MarkedCut.orderedCut_simple l.group kappa hS
  let hDF:=MarkedCut.orderedCut_disjoint l.group kappa hD
  let z:=componentPoint B hc l kappa hi hS hD beta q.root
  have hz:z∈cutOpen l.group F:=GlobalFactory.lift_mem l.group F _
  let HF:=source_lift_finite_area B.surface hc l
  let S:=recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root
  let Q:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
  let Gamma:=(starGroup B hc l beta h q).val
  let K:=(cutSurface (sourceGroup B.surface h) l F z).val.group
  let lK:=cutLift (sourceGroup B.surface h) l F z
  have hG:Gamma.val.group=K:=actual_sourceDeck (sourceGroup B.surface h) l F z HF hSF hDF hz
  have hDom:pieceDomain l.group F z=CoreCover.coreDomain K:=by
    have he:=nativeCut_source_core B hc h l F hSF hDF z hz
    change pieceDomain l.group F z=CoreCover.coreDomain
      (sourceDeck (finiteCutQuotientSurface l.group HF F hSF hDF z hz)) at he
    rw [actual_sourceDeck (sourceGroup B.surface h) l F z HF hSF hDF hz] at he
    exact he
  haveI : IsCancelSMul lK.group ℍ := by
    dsimp only [lK]
    rw [cutLift_group]
    infer_instance
  obtain ⟨hDeck,k,boundaries,hPer,_hk,hTube⟩:=TwoRootUnfold.actual_finite_cut_tube_area_at_equal_effective_group
    K Gamma hG lK l.group F hSF hDF z hz HF (cutLift_group (sourceGroup B.surface h) l F z).symm hDom
  have hArea:Q.model.surface.area univ=S.area univ:=by
    change (IntrinsicULift.liftSurface (finiteCutQuotientSurface l.group HF F hSF hDF z hz)).area univ=_
    exact IntrinsicULift.liftSurface_area_univ _
  have hPerimeter:boundaryLength Q.boundary=
      boundaryLength (IntrinsicBoundary.boundaryRealization l.group F z hz HF hSF hDF):=by
    rfl
  refine ⟨hDeck,?_⟩
  intro rho hrho
  rw [hArea,hPerimeter]
  exact hTube rho hrho

end WP.V5.Stage1.BoundedRecord
