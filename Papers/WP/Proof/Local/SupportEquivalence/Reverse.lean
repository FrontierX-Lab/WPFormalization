import Papers.WP.Proof.Local.HullComponents.Support
import Papers.WP.Proof.Local.SelectedSupport.Membership

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.SupportEquivalence
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FullWordCut WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding
open WP.External.ShortFillingGeometry
open WP.V5.Local.HullComponents WP.V5.Local.GraphOrbits WP.V5.Local.SelectedSupport
open WP.V5.Local.TupleAnnular WP.V5.Local.NativeWordHull WP.V5.Local.NativeCoreEmbedding WP.V5.Local.SupportConjugation
open WP.V5.Local.FilledComponent
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.NativeCoreDeck WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W) (SP : SupportingPieceClassics B hc)
  (l : SL2Lift (sourceDeck B.surface)) (s : SupportCluster B hc h W D)
  (hz : referencePoint B hc h W D SP s ∈ FiniteCut.cutOpen l.group (fullCutSL B hc h W D SP l))
  (hs : let := source_lift_free B.surface l
    ∀ c ∈ fullCutSL B hc h W D SP l,
      InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
        (Ico 0 (Classes.length l.group c)))
  (hd : let := source_lift_free B.surface l
    ∀ c ∈ fullCutSL B hc h W D SP l, ∀ d ∈ fullCutSL B hc h W D SP l, c ≠ d →
      Disjoint (Classes.trace l.group c) (Classes.trace l.group d))




/-- Exact reverse geometric comparison. If an ACTUAL nonannular ambient
word cluster has the fixed physical support, the same tuple fills the SAME
native core. The reference lift/core hull, component alignment and real
interior graph point are proved, not assumptions or interface fields. -/
theorem ambient_cluster_support_implies_native_full {j : ℕ} (a : Fin j → PSL2)
    (ha : ∀ i, a i ∈ subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
    (E : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (t : SupportCluster B hc h (shortBasedWords a) E)
    (hSame : filledInterior B hc h (shortBasedWords a) E SP t=filledInterior B hc h W D SP s) :
    wordHullFillsDomain (referenceNativeSurface B hc h W D SP l s hz hs hd) a := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  let N := referenceNativeSurface B hc h W D SP l s hz hs hd
  let F := clusterCurves B hc h (shortBasedWords a) E t.val
  let P := clusterSupport B hc h (shortBasedWords a) E SP t.val t.property
  let x := referencePoint B hc h W D SP s
  have hConn : IsPreconnected (carrier B F) := clusterCurves_preconnected B hc h (shortBasedWords a) E t.val
  have hSame' : P.piece.point '' intrinsicInterior P.piece.model=filledInterior B hc h W D SP s := hSame
  have hxY : B.surface.project x ∈ filledInterior B hc h W D SP s := referencePoint_mem B hc h W D SP s
  have hxHull : x ∈ B.surface.project ⁻¹' (B.surface.project ''
      interior (closedGeodesicHull (liftedCarrierComponent B F P.liftComponent))) := by
    change B.surface.project x ∈ B.surface.project ''
      interior (closedGeodesicHull (liftedCarrierComponent B F P.liftComponent))
    rw [←P.image_eq_hull,hSame']
    exact hxY
  have hCover := projected_hull_preimage_eq_union B hc F hConn P.liftComponent
  obtain ⟨d,hxd⟩ := mem_iUnion.mp (hCover.subset hxHull)
  have hClosure := support_lift_closure_eq_hull B hc l F hConn P d x hxd
  rw [hSame'] at hClosure
  change closure (referenceLift B hc h W D SP s)=closedGeodesicHull (liftedCarrierComponent B F d) at hClosure
  have hDomain : N.domain=closedGeodesicHull (liftedCarrierComponent B F d) := by
    change FiniteCut.pieceDomain l.group (fullCutSL B hc h W D SP l)
      (referencePoint B hc h W D SP s)=_
    rw [reference_domain_eq B hc h W D SP l s]
    exact hClosure
  obtain ⟨q,hqd⟩ := ConnectedComponents.surjective_coe d
  have hqD : q.val ∈ liftedCarrierComponent B F d := ⟨q.property,hqd⟩
  have hPre : IsPreconnected (liftedCarrierComponent B F d) := by
    rw [carrier_component_eq_componentIn B F d q hqd]
    exact isPreconnected_connectedComponentIn
  have hSub : liftedCarrierComponent B F d ⊆ N.domain := fun _ hz =>
    hDomain.symm.subset (CoreCover.hull_contains _ hz)
  have hMeet : (liftedCarrierComponent B F d ∩ interior N.domain).Nonempty := by
    by_contra hn
    have hFront : liftedCarrierComponent B F d ⊆ frontier N.domain := by
      intro z hzd
      rw [N.domain_closed.frontier_eq]
      exact ⟨hSub hzd,fun hzI => hn ⟨z,hzd,hzI⟩⟩
    have hNe := BoundaryWords.preconnected_frontier_hull_ne_domain l.group
      (fullCutSL B hc h W D SP l) hs hd (referencePoint B hc h W D SP s) hz
      (liftedCarrierComponent B F d) hFront hPre ⟨q.val,hqD⟩
    exact hNe hDomain.symm
  obtain ⟨z,hzd,hzI⟩ := hMeet
  have hUnion : (⋃ i, B.curves.trace (catalogCurve B hc h (shortBasedWords a) E i))=
      wordGraph B.surface a := catalogCurve_graph B hc h (shortBasedWords a) E
  have hAll := trace_cluster_component_eq B hc (catalogCurve B hc h (shortBasedWords a) E)
    t.val z hzd.1
  rw [hUnion] at hAll
  have hCluster : connectedComponentIn (B.surface.project ⁻¹' carrier B F) z=
      liftedCarrierComponent B F d := (carrier_component_eq_componentIn B F d ⟨z,hzd.1⟩ hzd.2).symm
  have hWhole : connectedComponentIn (B.surface.project ⁻¹' wordGraph B.surface a) z=
      liftedCarrierComponent B F d := hAll.trans hCluster
  have hzWhole : z ∈ B.surface.project ⁻¹' wordGraph B.surface a :=
    connectedComponentIn_subset _ _ (hWhole.symm.subset hzd)
  apply (reference_word_hull_iff_ambient_component B hc h W D SP l s hz hs hd a ha).mpr
  exact ⟨z,⟨hzI,hzWhole⟩,by rw [hWhole]; exact hDomain.symm⟩

end WP.V5.Local.SupportEquivalence
