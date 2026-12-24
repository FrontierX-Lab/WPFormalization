import Papers.WP.Proof.Local.TwoRootUnfold.TubeArea
import Papers.WP.Proof.Geometry.ActualCorePI1.Coordinates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups BigOperators
namespace WP.V5.Stage1.TwoRootUnfold
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.FiberLocalization
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut FiniteCut.IntrinsicBoundary
open WP.V5.Stage1.CoherentLift WP.V5.Stage1
open WP.Critical.ShortConfiguration

/-- Actual complete-cover collar area for the SAME original finite graph
core at the SAME chosen lift, with the SAME whole formal perimeter and
physical area. Real finite cut, group/domain and ULift identities are
proved internally; no tube/period/area dictionary is a Source field. -/
theorem actual_core_tube_area_with_whole_perimeter
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface)) (F : Finset B.curves.Primitive)
    (q : ℍ) (hq : B.surface.project q ∈ carrier B F)
    (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
    (hN : N.support=carrier B F) (hNon : 2 ≤ F.card ∨ ∃ gamma ∈ F, ¬SimpleTrace B gamma)
    (Gamma : SurfaceGroup) (hGamma : Gamma.val.group=CarrierHull.carrierPSLGroup B hc l F q hq) :
    let Q := CoreAmbientCut.actualCorePiece B hc l F q hq N hN hNon
    ∃ (hDeck : sourceDeck Q.model.surface=Gamma.val.group) (k : ℕ) (beta : BoundarySystem Gamma k),
      (∑ i, beta.lengths i)=boundaryLength Q.boundary ∧
      ∀ r : ℝ, 0 ≤ r →
        area Gamma (coreNeighborhood Gamma Q.model.surface.domain
          (source_core_invariant Q.model.surface Gamma hDeck) r) =
          Q.model.surface.area univ+ENNReal.ofReal (boundaryLength Q.boundary*Real.sinh r) := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  let lK := CarrierNative.inheritedLift B hc l F q hq
  let := CarrierNative.inheritedLift_free B hc l F q hq
  let C := CorePI1.actualBoundaryCut B hc l F q hq N hN hNon
  let hz := CorePI1.actualBoundaryCut_point B hc l F q hq N hN hNon
  let hs := CorePI1.actualBoundaryCut_simple B hc l F q hq N hN hNon
  let hd := CorePI1.actualBoundaryCut_disjoint B hc l F q hq N hN hNon
  let S := finiteCutQuotientSurface l.group (source_lift_finite_area B.surface hc l) C hs hd q hz
  let Q := CoreAmbientCut.actualCorePiece B hc l F q hq N hN hNon
  dsimp only
  have hDom : Q.model.surface.domain=S.domain := by
    dsimp only [Q]
    rw [CorePI1.actualCorePiece_as_sourceCut B hc l F q hq N hN hNon]
    rfl
  have hArea : Q.model.surface.area univ=S.area univ := by
    have he := congrArg (fun P : IntrinsicPiece B => P.model.surface.area univ)
      (CorePI1.actualCorePiece_as_sourceCut B hc l F q hq N hN hNon)
    exact he.trans (IntrinsicULift.liftSurface_area_univ S)
  have hPer : boundaryLength Q.boundary=boundaryLength (boundaryRealization l.group C q hz
      (source_lift_finite_area B.surface hc l) hs hd) := by
    dsimp only [Q]
    rw [CorePI1.actualCorePiece_as_sourceCut B hc l F q hq N hN hNon]
    rfl
  have hDomain : pieceDomain l.group C q=CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l F q hq) :=
    hDom.symm.trans (CoreAmbientCut.actualCorePiece_domain B hc l F q hq N hN hNon)
  obtain ⟨hNative,k,beta,hBeta,_hk,hTube⟩ := actual_finite_cut_tube_area_at_equal_effective_group
    _ Gamma hGamma lK l.group C hs hd q hz (source_lift_finite_area B.surface hc l)
    (CorePI1.actualBoundaryCut_group B hc l F q hq N hN hNon) hDomain
  have hDeck : sourceDeck Q.model.surface=Gamma.val.group :=
    (WP.V5.Local.NativeCoreDeck.sourceDeck_eq_of_lift Q.model.surface _ lK
      (CoreAmbientCut.actualCorePiece_group B hc l F q hq N hN hNon)).trans hGamma.symm
  refine ⟨hDeck,k,beta,hBeta.trans hPer.symm,?_⟩
  intro r hr
  have hSets : coreNeighborhood Gamma Q.model.surface.domain
      (source_core_invariant Q.model.surface Gamma hDeck) r =
      coreNeighborhood Gamma S.domain (source_core_invariant S Gamma hNative) r := by
    ext p
    induction p using Quotient.inductionOn with
    | h x =>
      change infDist x Q.model.surface.domain ≤ r ↔ infDist x S.domain ≤ r
      rw [hDom]
  rw [hSets,hArea,hPer]
  exact hTube r hr

end WP.V5.Stage1.TwoRootUnfold
