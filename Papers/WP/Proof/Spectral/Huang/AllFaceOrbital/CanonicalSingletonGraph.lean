import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairCoreBorel
import Papers.WP.Proof.Local.BorderedSource.PrimitiveCoordinates
import Papers.WP.Proof.Local.BoundaryWords.PointComponents
import Papers.WP.Proof.Local.CoreMarking.CoreInvariance
import Papers.WP.Proof.Local.ClusterHulls.HullTransport

/-! The original canonical quotient coordinates identify the complete
upstairs trace with the actual one-word geodesic graph. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups
universe u v w x y

namespace WP.V5.AllFaceOrbital

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier
open WP.V5.Local.SupportConjugation WP.V5.Local.WordLines WP.V5.Local.WordMinimum
open WP.V5.Local.ClusterHulls
open WP.V5.Local.BoundaryWords WP.V5.Stage1 WP.V5.NSSecond
open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicModel.CompleteFiniteType

private theorem marked_axis_subset_core {Γ : SurfaceGroup} (a : PSLAxis Γ) (t : ℝ) :
    a.axis t ∈ CoreCover.coreDomain (Deck Γ) := by
  have hA : IsAxial (a.deck : PSL2) :=
    ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  apply CoreCover.axisSet_subset_core (Deck Γ) (a.deck : PSL2) a.deck.property hA
  rw [axisSet_eq_range _ _ a.isometry _ a.period_pos a.translates]
  exact mem_range_self t

/-- In the actual marked coordinates the complete upstairs trace is the
literal graph of one original primitive axial word and all deck translates. -/
theorem marked_singleton_graphHull_iff_componentCoreFull
    {Γ : SurfaceGroup} (B : BorderedGeometry.{x, y}) (C : CoreCoordinateRealization B.surface Γ)
    (a : PSLAxis Γ) :
    graphHullFillsDomain B.surface (B.curves.trace (B.curves.classOf (C.markedAxisEquiv a))) ↔
      componentCoreFull Γ (exactAxisWords (fun _ : Fin 1 => (a.deck : PSL2))) := by
  classical
  let K := CoreCover.coreDomain (Deck Γ)
  let J := B.curves.trace (B.curves.classOf (C.markedAxisEquiv a))
  let W := exactAxisWords (fun _ : Fin 1 => (a.deck : PSL2))
  have hW : W = {(a.deck : PSL2)} := by
    ext p
    simp [W,exactAxisWords]
  let e := pslToIsometryHom C.coordinate
  have hCore : B.surface.domain = e '' K := C.domain_eq
  have hAxis := axisSet_eq_range (a.deck : PSL2) a.axis a.isometry a.period
    a.period_pos a.translates
  have hAx : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  let b : axialWords W := ⟨a.deck,Finset.mem_filter.mpr ⟨by rw [hW]; simp,hAx⟩⟩
  have hTr : J = C.point '' range (markedAxisCorePoint a) :=
    (C.marked_axis_class_length_trace B.curves a).2
  have hProj (z : ℍ) (hz : z ∈ K) :
      C.point ⟨Representation.projection Γ z,⟨z,hz,rfl⟩⟩ = B.surface.project (e z) :=
    C.point_projection z hz
  have hGraph : upstairsGraph B.surface J = e '' WP.V5.Local.WordMinimum.wordGraph Γ W := by
    ext z
    constructor
    · rintro ⟨hz,hzJ⟩
      obtain ⟨q,hq,rfl⟩ := hCore ▸ hz
      obtain ⟨_,⟨t,rfl⟩,he⟩ := hTr.subset hzJ
      have hEq : Representation.projection Γ (a.axis t) = Representation.projection Γ q := by
        rw [←hProj q hq] at he
        exact congrArg Subtype.val (C.point.injective he)
      obtain ⟨g,hgz⟩ := (Representation.projection_eq_iff Γ _ _).mp hEq
      refine ⟨q,?_ ,rfl⟩
      exact mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨g,a.axis t,hAxis.symm ▸ mem_range_self t,hgz⟩⟩
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨d,hq⟩ := mem_iUnion.mp hq
      obtain ⟨g,p,hp,hyp⟩ := mem_iUnion.mp hq
      have hd : d.val = (a.deck : PSL2) := by
        have h := (Finset.mem_filter.mp d.property).1
        exact Finset.mem_singleton.mp (Eq.mp (congrArg (fun F => d.val ∈ F) hW) h)
      have hp' : p ∈ range a.axis := hAxis ▸ (hd ▸ hp)
      obtain ⟨t,rfl⟩ := hp'
      have hEq := (Representation.projection_eq_iff Γ _ _).mpr ⟨g,hyp⟩
      have hqK : q ∈ K := by
        rw [←hyp]
        change (g : PSL2) • a.axis t ∈ CoreCover.coreDomain Γ.val.group
        rw [←WP.V5.Local.CoreMarking.coreDomain_smul Γ g]
        exact mem_image_of_mem _ (marked_axis_subset_core a t)
      refine ⟨hCore.symm ▸ (mem_image_of_mem e hqK),hTr.symm.subset ?_⟩
      refine ⟨markedAxisCorePoint a t,mem_range_self t,?_⟩
      rw [←hProj q hqK]
      exact congrArg C.point (Subtype.ext hEq)
  have hComp (q : ℍ) (hq : q ∈ WP.V5.Local.WordMinimum.wordGraph Γ W) :
      connectedComponentIn (e '' WP.V5.Local.WordMinimum.wordGraph Γ W) (e q) =
      e '' connectedComponentIn (WP.V5.Local.WordMinimum.wordGraph Γ W) q :=
    (e.toHomeomorph.image_connectedComponentIn hq).symm
  rw [graphHullFillsDomain_iff_point,hGraph,hCore]
  change (∃ z ∈ e '' WP.V5.Local.WordMinimum.wordGraph Γ W,
      closedGeodesicHull (connectedComponentIn (e '' WP.V5.Local.WordMinimum.wordGraph Γ W) z) =
        e '' K) ↔ ∃ q ∈ WP.V5.Local.WordMinimum.wordGraph Γ W,
          closedGeodesicHull (connectedComponentIn (WP.V5.Local.WordMinimum.wordGraph Γ W) q) = K
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,h⟩
    rw [hComp q hq,hull_image] at h
    exact ⟨q,hq,e.injective.image_injective h⟩
  · rintro ⟨q,hq,h⟩
    refine ⟨e q,mem_image_of_mem e hq,?_⟩
    rw [hComp q hq,hull_image,h]

end WP.V5.AllFaceOrbital
