import Papers.WP.Proof.Geometry.ActualCutFillingMinimum.Boundary
import Papers.WP.Proof.Geometry.ActualFiniteCutFillingLift.Transfer
import Papers.WP.Proof.Spectral.Huang.PrimitiveCarrierSource.Geometry
import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.Support

/-! Actual topological FullFilling on ANY source finite-cut component
implies the physical minimum for its original nonsimple interior curve.
The minimum factory appears only in VALUE; the result is its pure meaning. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uB vB
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.CutFillingMinimum
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortFullFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.CutSimplicity WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift
open WP.V5.Stage1.PrimitiveNetwork WP.V5.Stage1.CarrierSourceExistence WP.V5.Stage1.CarrierReverse
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

/-- Genuine minimum conclusion for the SAME actual original nonsimple
primitive. Containment/projection are physical input geometry, not a desired
minimum equality, cut compatibility, estimate or recording law. -/
theorem cut_filling_minimal_carrier
    {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} Psi}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
    (B:BorderedGeometry.{uB,vB}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
    (l:SL2Lift (sourceDeck B.surface))
    (F:Finset (Classes.Primitive l.group))
    (hs:let :=source_lift_free B.surface l
      ∀a∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
        (Ico 0 (Classes.length l.group a)))
    (hd:let :=source_lift_free B.surface l
      ∀a∈F,∀b∈F,a≠b→Disjoint (Classes.trace l.group a) (Classes.trace l.group b))
    (z:ℍ) (hz:z∈cutOpen l.group F) :
    let :=source_lift_discrete B.surface l
    let :=source_lift_free B.surface l
    let Q0:=IntrinsicBoundary.intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd
    let P0:=sourcePiece B hc l Q0
    ∀(gamma:B.curves.Primitive),¬SimpleTrace B gamma →
      ∀alpha:P0.model.curves.Primitive,P0.primitiveProjection alpha=gamma →
      B.curves.trace gamma⊆P0.point '' intrinsicInterior P0.model →
      FullFilling P0.model P0.boundary alpha →
      MinimalCarrierImage B gamma (P0.point '' intrinsicInterior P0.model) :=by
  let :=source_lift_discrete B.surface l
  let :=source_lift_free B.surface l
  dsimp only
  intro gamma hNS alpha hAlpha hContain hFill
  let Q0:=IntrinsicBoundary.intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd
  let P0:=sourcePiece B hc l Q0
  let RP:=sourcePiece_region B hc l Q0
    (RegionCompletion.intrinsicRegionData l.group F z hz hs hd (source_lift_finite_area B.surface hc l))
  let BP:=sourcePiece_boundaryData B hc l Q0
    (IntrinsicBoundary.intrinsicBoundaryData l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)
  let Q:=actualNonsimpleSupport B hc l gamma hNS
  have hSub:Q.piece.point '' intrinsicInterior Q.piece.model⊆P0.point '' intrinsicInterior P0.model:=by
    apply Q.minimal P0 RP BP
    intro delta hd0
    have he:delta=gamma:=Finset.mem_singleton.mp hd0
    subst delta
    exact hContain
  have hEq:Q.piece.point '' intrinsicInterior Q.piece.model=P0.point '' intrinsicInterior P0.model:=by
    by_contra hNe
    have hQn:(Q.piece.point '' intrinsicInterior Q.piece.model).Nonempty:=
      (WP.Critical.ShortConfiguration.primitive_trace_nonempty B gamma).mono
        (Q.contains gamma (Finset.mem_singleton_self gamma))
    obtain ⟨j,hMeet⟩:=proper_nested_boundary_meeting B Q.piece Q.region _ P0.image_connected hSub hQn hNe
    let delta:=Q.piece.primitiveProjection (Q.piece.boundary.curve j)
    have hDelta:B.curves.trace delta⊆P0.point '' intrinsicInterior P0.model:=
      nested_boundary_trace_subset B hc P0 Q.piece RP Q.region hSub j hMeet
    obtain ⟨beta,hBeta,hBetaInterior⟩:=WP.V5.Stage1.SupportFilling.exists_native_primitive_interior P0 RP delta hDelta
    have hDisjAmbient:Disjoint (B.curves.trace delta) (B.curves.trace gamma):=
      (disjoint_frontier_iff_isOpen.mpr Q.piece.image_open).mono
        (boundary_trace_subset_frontier B Q.piece Q.region j)
        (Q.contains gamma (Finset.mem_singleton_self gamma))
    have hDisj:Disjoint (P0.model.curves.trace beta) (P0.model.curves.trace alpha):=by
      apply Set.disjoint_left.mpr
      intro p hpB hpA
      apply Set.disjoint_left.mp hDisjAmbient
      · rw [←hBeta,WP.Critical.PantsCluster.intrinsicPiece_trace_projection]
        exact ⟨p,hpB,rfl⟩
      · rw [←hAlpha,WP.Critical.PantsCluster.intrinsicPiece_trace_projection]
        exact ⟨p,hpA,rfl⟩
    exact WP.V5.CutFillingLift.sourcePiece_fullFilling_intersects_interior W0 B hc h l F hs hd z hz
      alpha beta hFill hBetaInterior hDisj
  refine ⟨hContain,?_⟩
  intro Z RZ BZ hZ
  rw [←hEq]
  apply Q.minimal Z RZ BZ
  intro delta hd0
  have he:delta=gamma:=Finset.mem_singleton.mp hd0
  subst delta
  exact hZ

end WP.V5.CutFillingMinimum
