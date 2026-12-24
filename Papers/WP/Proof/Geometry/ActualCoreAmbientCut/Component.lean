import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.Catalogue
import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.NoInterior
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Group

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CoreAmbientCut
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open ConvexDomain

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive) (z : ℍ)
  (hz : B.surface.project z ∈ carrier B s)
local notation "C" => CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)
local notation "Γ" => SL2Lift.group (CarrierNative.inheritedLift B hc l s z hz)
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
local instance : DiscreteTopology Γ := CarrierNative.inheritedLift_discrete B hc l s z hz
local instance : IsCancelSMul Γ ℍ := CarrierNative.inheritedLift_free B hc l s z hz

theorem frontier_subset_upstairsCut (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) : frontier C ⊆ FiniteCut.upstairsCut l.group (ambientBoundaryCut B hc l s z hz o ho hgeo hB) := by
  intro x hx
  change OrbitSurface.projection l.group x ∈ FiniteCut.cutTrace l.group (ambientBoundaryCut B hc l s z hz o ho hgeo hB)
  rw [ambientBoundaryCut_cutTrace]
  exact ⟨x, hx, rfl⟩

/-- All ambient translates of physical core boundary geodesics avoid
the core interior; thus this is the TRUE ambient cut complement. -/
theorem interior_subset_cutOpen (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) : interior C ⊆ FiniteCut.cutOpen l.group (ambientBoundaryCut B hc l s z hz o ho hgeo hB) := by
  intro x hx hcut
  change OrbitSurface.projection l.group x ∈ FiniteCut.cutTrace l.group (ambientBoundaryCut B hc l s z hz o ho hgeo hB) at hcut
  rw [ambientBoundaryCut_cutTrace] at hcut
  obtain ⟨y, hy, he⟩ := hcut
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff l.group y x).mp he
  have hax : a • y ∈ interior C := by rw [ha]; exact hx
  exact smul_frontier_not_mem_interior B hc l s z hz o ho a y hy hax

/-- The actual original ambient finite cut has precisely the SAME true
monodromy core interior as its chosen connected component. -/
theorem cutComponent_eq_interior (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) : FiniteCut.cutComponent l.group (ambientBoundaryCut B hc l s z hz o ho hgeo hB) o = interior C := by
  have hSub := interior_subset_cutOpen B hc l s z hz o ho hgeo hB
  have hInt := CoreInterior.geodesic_convex_interior_preconnected C (CoreCover.coreDomain_convex _)
  have hRight : interior C ⊆ FiniteCut.cutComponent l.group (ambientBoundaryCut B hc l s z hz o ho hgeo hB) o :=
    hInt.subset_connectedComponentIn ho hSub
  have hPre : IsPreconnected (FiniteCut.cutComponent l.group (ambientBoundaryCut B hc l s z hz o ho hgeo hB) o) := isPreconnected_connectedComponentIn
  have hCover : FiniteCut.cutComponent l.group (ambientBoundaryCut B hc l s z hz o ho hgeo hB) o ⊆ interior C ∪ Cᶜ := by
    intro x hx
    by_cases hxC : x ∈ C
    · left
      apply (mem_interior_iff_notMem_frontier hxC).mpr
      intro hxF
      exact (FiniteCut.cutComponent_subset l.group (ambientBoundaryCut B hc l s z hz o ho hgeo hB) o hx)
        (frontier_subset_upstairsCut B hc l s z hz o ho hgeo hB hxF)
    · exact Or.inr hxC
  have hDis : Disjoint (interior C) Cᶜ :=
    Set.disjoint_left.mpr (fun _ hx hn => hn (interior_subset hx))
  have hLeft := hPre.subset_left_of_subset_union isOpen_interior
    (CoreCover.coreDomain_closed _).isOpen_compl hDis hCover
    ⟨o, FiniteCut.mem_cutComponent l.group (ambientBoundaryCut B hc l s z hz o ho hgeo hB) o (hSub ho), ho⟩
  exact Subset.antisymm hLeft hRight

theorem pieceDomain_eq (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) : FiniteCut.pieceDomain l.group (ambientBoundaryCut B hc l s z hz o ho hgeo hB) o = C := by
  change closure (FiniteCut.cutComponent l.group (ambientBoundaryCut B hc l s z hz o ho hgeo hB) o) = C
  rw [cutComponent_eq_interior B hc l s z hz o ho hgeo hB]
  exact CoreDoubleSeam.closure_interior_domain C (CoreCover.coreDomain_closed _)
    (CoreCover.coreDomain_convex _) o ho

/-- The actual original ambient component's literal matrix stabilizer
image is the existing inherited TRUE monodromy subgroup. -/
theorem pieceGroup_eq (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) : FiniteCut.pieceGroup l.group (ambientBoundaryCut B hc l s z hz o ho hgeo hB) o = Γ := by
  apply le_antisymm
  · intro g hg
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hg
    have hoU : o ∈ FiniteCut.cutComponent l.group (ambientBoundaryCut B hc l s z hz o ho hgeo hB) o := by
      rw [cutComponent_eq_interior B hc l s z hz o ho hgeo hB]
      exact ho
    have hao : a • o ∈ FiniteCut.cutComponent l.group (ambientBoundaryCut B hc l s z hz o ho hgeo hB) o := by
      change (fun x : ℍ => a • x) '' FiniteCut.cutComponent l.group (ambientBoundaryCut B hc l s z hz o ho hgeo hB) o =
        FiniteCut.cutComponent l.group (ambientBoundaryCut B hc l s z hz o ho hgeo hB) o at ha
      exact ha.subset ⟨o, hoU, rfl⟩
    rw [cutComponent_eq_interior B hc l s z hz o ho hgeo hB] at hao
    have hmem := CorePrimitive.deck_mem_of_core_interior_overlap B hc l s z hz a o ho hao
    rw [CarrierNative.inheritedLift_group_eq]
    exact ⟨a, hmem, rfl⟩
  · intro g hg
    let b : Γ := ⟨g, hg⟩
    let a : l.group := ⟨g, CarrierNative.inheritedLift_group_le B hc l s z hz hg⟩
    refine Subgroup.mem_map.mpr ⟨a, ?_, rfl⟩
    apply FiniteCut.mem_pieceStabilizer_of_point l.group (ambientBoundaryCut B hc l s z hz o ho hgeo hB) o a o
    · rw [cutComponent_eq_interior B hc l s z hz o ho hgeo hB]
      exact ho
    · rw [cutComponent_eq_interior B hc l s z hz o ho hgeo hB]
      exact CoreDoubleSeam.original_smul_mem_interior Γ C
        (CarrierNative.core_invariant B hc l s z hz) b o ho

end WP.V5.Stage1.CoreAmbientCut
