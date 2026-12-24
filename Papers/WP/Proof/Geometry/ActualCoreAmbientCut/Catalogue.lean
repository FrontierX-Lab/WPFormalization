import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.Classes
import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Catalogue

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

/-- The actual finite AMBIENT cut: only duplicate ambient primitive
classes are deduplicated. The full native formal-side catalogue is
retained separately. -/
def ambientBoundaryCut (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) : Finset (Classes.Primitive l.group) :=
  Finset.image (promoteNativeClass B hc l s z hz o ho) (CompactCoreBoundary.boundaryClasses Γ C
    (CarrierNative.core_invariant B hc l s z hz) (CoreCover.coreDomain_closed _) hgeo hB)

theorem native_boundary_axis_frontier (hgeo : LocallyGeodesicBoundary C)
    (hB : IsCompact (boundary Γ C)) (c : Classes.Primitive Γ) (hcF : c ∈ (CompactCoreBoundary.boundaryClasses Γ C
    (CarrierNative.core_invariant B hc l s z hz) (CoreCover.coreDomain_closed _) hgeo hB)) :
    range (Classes.representative Γ c).axis ⊆ frontier C := by
  have hp := (CompactCoreBoundary.mem_boundaryClasses Γ C
    (CarrierNative.core_invariant B hc l s z hz) (CoreCover.coreDomain_closed _) hgeo hB c).mp hcF
  intro x hx
  rw [← preimage_frontier Γ C (CarrierNative.core_invariant B hc l s z hz)]
  exact hp ⟨x, hx, rfl⟩

theorem ambientBoundaryCut_simple (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) (c : Classes.Primitive l.group)
    (hcF : c ∈ ambientBoundaryCut B hc l s z hz o ho hgeo hB) :
    Set.InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)) := by
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hcF
  exact promoteNativeClass_simple B hc l s z hz o ho hgeo d
    (native_boundary_axis_frontier B hc l s z hz hgeo hB d hd)

theorem ambientBoundaryCut_disjoint (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) (c : Classes.Primitive l.group)
    (hcF : c ∈ ambientBoundaryCut B hc l s z hz o ho hgeo hB)
    (d : Classes.Primitive l.group) (hdF : d ∈ ambientBoundaryCut B hc l s z hz o ho hgeo hB)
    (hne : c ≠ d) : Disjoint (Classes.trace l.group c) (Classes.trace l.group d) := by
  obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hcF
  obtain ⟨d₀, hd₀, rfl⟩ := Finset.mem_image.mp hdF
  exact promoteNativeClass_disjoint B hc l s z hz o ho hgeo c₀ d₀
    (native_boundary_axis_frontier B hc l s z hz hgeo hB c₀ hc₀)
    (native_boundary_axis_frontier B hc l s z hz hgeo hB d₀ hd₀) hne

/-- ENTIRE primitive traces, not selected points or scalar lengths. -/
theorem promoteNativeClass_trace (o : ℍ) (ho : o ∈ interior C) (c : Classes.Primitive Γ) :
    Classes.trace l.group (promoteNativeClass B hc l s z hz o ho c) =
      OrbitSurface.projection l.group '' range (Classes.representative Γ c).axis := by
  rw [promoteNativeClass, Classes.trace_classOf]
  rfl

/-- The entire finite ambient cut is exactly the actual projected
physical frontier of the SAME core. -/
theorem ambientBoundaryCut_cutTrace (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) :
    FiniteCut.cutTrace l.group (ambientBoundaryCut B hc l s z hz o ho hgeo hB) =
      OrbitSurface.projection l.group '' frontier C := by
  ext p
  constructor
  · rintro ⟨c, hcF, hp⟩
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hcF
    rw [promoteNativeClass_trace] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact ⟨x, native_boundary_axis_frontier B hc l s z hz hgeo hB d hd hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hxQ : OrbitSurface.projection Γ x ∈ frontier (imageDomain Γ C) := by
      change x ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C)
      rw [preimage_frontier Γ C (CarrierNative.core_invariant B hc l s z hz)]
      exact hx
    rw [← CompactCoreBoundary.boundaryClasses_union Γ C
      (CarrierNative.core_invariant B hc l s z hz) (CoreCover.coreDomain_closed _) hgeo hB] at hxQ
    obtain ⟨c, hcF, y, hy, he⟩ := mem_iUnion₂.mp hxQ
    obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ y x).mp he
    let aA : l.group := ⟨a, CarrierNative.inheritedLift_group_le B hc l s z hz a.property⟩
    have hπ : OrbitSurface.projection l.group y = OrbitSurface.projection l.group x := by
      rw [← ha]
      exact (OrbitSurface.projection_smul l.group aA y).symm
    refine ⟨promoteNativeClass B hc l s z hz o ho c, Finset.mem_image.mpr ⟨c, hcF, rfl⟩, ?_⟩
    rw [promoteNativeClass_trace]
    exact ⟨y, hy, hπ⟩

end WP.V5.Stage1.CoreAmbientCut
