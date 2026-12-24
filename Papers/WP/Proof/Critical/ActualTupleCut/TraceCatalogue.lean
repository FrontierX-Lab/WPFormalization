import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Source
import Papers.WP.Proof.Critical.ShortConfigurationRecordingIntersections
import Mathlib.Order.Interval.Set.Infinite
import Papers.WP.Proof.Critical.ActualTupleCut.GlobalCatalogue
import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.Piece
import Papers.WP.Proof.Local.CarrierCut.Catalogue

/-! A full original primitive trace cannot be contained in a finite union
of different primitive traces. The proof uses genuine finite intersection
parameter sets, with no simplicity or global segment assumption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v
open scoped Classical
namespace WP.V5.Stage1.ActualTupleCut
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Critical.ShortConfiguration
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain

theorem primitive_mem_of_trace_subset_union (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (l : SL2Lift (sourceDeck B.surface))
    (F : Finset B.curves.Primitive) (γ : B.curves.Primitive)
    (htrace : B.curves.trace γ⊆⋃δ∈F,B.curves.trace δ) : γ∈F := by
  by_contra hn
  have hfinite : (⋃δ∈F,Prod.fst '' FinitePrimitive.sourceIntersectionParameters
      B.surface B.curves γ δ).Finite := by
    apply F.finite_toSet.biUnion
    intro δ hδ
    exact (FinitePrimitive.sourceIntersectionParameters_finite B.surface B.curves hc l γ δ
      (by intro he;exact hn (he ▸ hδ))).image Prod.fst
  have hsub : Ico 0 (B.curves.length γ)⊆
      ⋃δ∈F,Prod.fst '' FinitePrimitive.sourceIntersectionParameters B.surface B.curves γ δ := by
    intro t ht
    have hp : curveParam B γ t∈B.curves.trace γ:=⟨_,mem_range_self t,rfl⟩
    obtain ⟨δ,hδ,hpδ⟩:=Set.mem_iUnion₂.mp (htrace hp)
    obtain ⟨s,hs,he⟩:=trace_has_period_parameter B δ (curveParam B γ t) hpδ
    exact Set.mem_iUnion₂.mpr ⟨δ,hδ,(t,s),⟨ht,hs,he.symm⟩,rfl⟩
  exact Set.Ico_infinite (B.curves.representative γ).period_pos (hfinite.subset hsub)

theorem finite_catalogue_eq_of_trace_union_eq (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (l : SL2Lift (sourceDeck B.surface))
    (F G : Finset B.curves.Primitive)
    (he : (⋃γ∈F,B.curves.trace γ)=⋃δ∈G,B.curves.trace δ) : F=G := by
  ext γ
  constructor
  · intro hγ
    apply primitive_mem_of_trace_subset_union B hc l G γ
    intro p hp
    rw [←he]
    exact Set.mem_iUnion₂.mpr ⟨γ,hγ,hp⟩
  · intro hγ
    apply primitive_mem_of_trace_subset_union B hc l F γ
    intro p hp
    rw [he]
    exact Set.mem_iUnion₂.mpr ⟨γ,hγ,hp⟩

theorem boundary_catalogue_trace_union (B : BorderedGeometry.{u,v}) (Q : IntrinsicPiece B) :
    (⋃δ∈WP.V5.CarrierCut.boundaryCatalogue B Q,B.curves.trace δ)=
      ⋃j,B.curves.trace (Q.primitiveProjection (Q.boundary.curve j)) := by
  ext p
  simp [WP.V5.CarrierCut.boundaryCatalogue]

section Native
open scoped UpperHalfPlane MatrixGroups _root_.Topology
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=CoherentLift.source_lift_free B.surface l
local notation "E" => CoherentLift.sourceIsometry B.surface hc l
local notation "e" => CoherentLift.primitiveEquiv B.surface hc B.curves l

theorem source_native_catalogue_trace_union (F : Finset (Classes.Primitive l.group)) :
    E '' FiniteCut.cutTrace l.group F=
      ⋃δ∈F.image (e).symm,B.curves.trace δ := by
  ext p
  constructor
  · rintro ⟨q,⟨c,hc',hq⟩,hqp⟩
    refine Set.mem_iUnion₂.mpr ⟨(e).symm c,Finset.mem_image.mpr ⟨c,hc',rfl⟩,?_⟩
    have he:=CoherentLift.primitiveEquiv_trace B.surface hc B.curves l ((e).symm c)
    simp only [Equiv.apply_symm_apply] at he
    rw [←he]
    exact ⟨q,hq,hqp⟩
  · intro hp
    obtain ⟨δ,hδ,hpδ⟩:=Set.mem_iUnion₂.mp hp
    obtain ⟨c,hc',rfl⟩:=Finset.mem_image.mp hδ
    have he:=CoherentLift.primitiveEquiv_trace B.surface hc B.curves l ((e).symm c)
    simp only [Equiv.apply_symm_apply] at he
    rw [←he] at hpδ
    obtain ⟨q,hq,hqp⟩:=hpδ
    exact ⟨q,⟨c,hc',hq⟩,hqp⟩

variable (s : Finset B.curves.Primitive) (z : ℍ) (hz : B.surface.project z∈WP.External.ShortSupportingPieceGeometry.carrier B s)
local notation "C" => CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)
local notation "G1" => SL2Lift.group (CarrierNative.inheritedLift B hc l s z hz)
local instance : DiscreteTopology G1:=CarrierNative.inheritedLift_discrete B hc l s z hz
local instance : IsCancelSMul G1 ℍ:=CarrierNative.inheritedLift_free B hc l s z hz

theorem source_core_piece_frontier (o : ℍ) (ho : o∈interior C)
    (hC : LocallyGeodesicBoundary C) (hB : IsCompact (boundary G1 C)) :
    frontier ((CoreAmbientCut.sourceCorePiece B hc l s z hz o ho hC hB).point ''
      intrinsicInterior (CoreAmbientCut.sourceCorePiece B hc l s z hz o ho hC hB).model)=
        B.surface.project '' frontier C := by
  let F:=CoreAmbientCut.ambientBoundaryCut B hc l s z hz o ho hC hB
  have hOpen:=CoreAmbientCut.interior_subset_cutOpen B hc l s z hz o ho hC hB ho
  have hNative:=FiniteCut.RegionCompletion.frontier_ambientComponentImage l.group F o hOpen
    (CoreAmbientCut.ambientBoundaryCut_simple B hc l s z hz o ho hC hB)
    (CoreAmbientCut.ambientBoundaryCut_disjoint B hc l s z hz o ho hC hB)
  change frontier (OrbitSurface.projection l.group '' FiniteCut.cutComponent l.group F o)=
    OrbitSurface.projection l.group '' frontier (FiniteCut.pieceDomain l.group F o) at hNative
  rw [CoreAmbientCut.cutComponent_eq_interior,CoreAmbientCut.pieceDomain_eq] at hNative
  rw [CoreAmbientCut.sourceCorePiece_image]
  have hImage : B.surface.project '' interior C=E '' (OrbitSurface.projection l.group '' interior C) := by
    rw [Set.image_image]
    rfl
  rw [hImage]
  have hh:=(E).toHomeomorph.image_frontier (OrbitSurface.projection l.group '' interior C)
  change E '' frontier (OrbitSurface.projection l.group '' interior C)=
    frontier (E '' (OrbitSurface.projection l.group '' interior C)) at hh
  rw [←hh,hNative,Set.image_image]
  rfl

/-- The ENTIRE physical formal-boundary catalogue of this SAME original
intrinsic completion is the original image of its actual native cut. The
proof uses complete physical frontiers and genuine finite intersections;
it does not identify different formal slots or infer metric data from images. -/
theorem source_core_piece_boundary_catalogue (o : ℍ) (ho : o∈interior C)
    (hC : LocallyGeodesicBoundary C) (hB : IsCompact (boundary G1 C)) :
    WP.V5.CarrierCut.boundaryCatalogue B
      (CoreAmbientCut.sourceCorePiece B hc l s z hz o ho hC hB)=
        (CoreAmbientCut.ambientBoundaryCut B hc l s z hz o ho hC hB).image (e).symm := by
  apply finite_catalogue_eq_of_trace_union_eq B hc l
  calc
    _ = frontier ((CoreAmbientCut.sourceCorePiece B hc l s z hz o ho hC hB).point ''
        intrinsicInterior (CoreAmbientCut.sourceCorePiece B hc l s z hz o ho hC hB).model) :=
      (boundary_catalogue_trace_union B _).trans
        (CoreAmbientCut.sourceCorePiece_region B hc l s z hz o ho hC hB).frontier_image.symm
    _ = B.surface.project '' frontier C:=source_core_piece_frontier B hc l s z hz o ho hC hB
    _ = E '' FiniteCut.cutTrace l.group (CoreAmbientCut.ambientBoundaryCut B hc l s z hz o ho hC hB) := by
      rw [CoreAmbientCut.ambientBoundaryCut_cutTrace,Set.image_image]
      rfl
    _ = _:=source_native_catalogue_trace_union B hc l _

end Native

end WP.V5.Stage1.ActualTupleCut
