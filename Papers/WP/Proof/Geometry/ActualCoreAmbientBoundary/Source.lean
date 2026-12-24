import Papers.WP.Proof.Geometry.ActualCoreAmbientBoundary.Contact
import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Simplicity
import Papers.WP.Proof.Geometry.ActualCarrierNative.Core

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CoreAmbientBoundary
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open Axial ConvexDomain

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive) (z : ℍ)
  (hz : B.surface.project z ∈ carrier B s)
local notation "C" => CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)
local notation "Γ" => SL2Lift.group (CarrierNative.inheritedLift B hc l s z hz)
local instance : DiscreteTopology Γ := CarrierNative.inheritedLift_discrete B hc l s z hz
local instance : IsCancelSMul Γ ℍ := CarrierNative.inheritedLift_free B hc l s z hz

/-- Boundary-axis projection fibers in the ORIGINAL ambient source are
exactly integer native periods. The actual monodromy membership needed
for this is proved from boundary contact. -/
theorem boundary_axis_original_congruence (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (u : PrimitiveAxis (DeckGroup Γ) univ)
    (hu : range u.axis ⊆ frontier C) (r t : ℝ)
    (he : B.surface.project (u.axis r) = B.surface.project (u.axis t)) :
    ∃ n : ℤ, t = r + n * u.period := by
  let g := (deckEquiv Γ).symm u.deck
  have hd : u.deck = deckEquiv Γ g := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hg := representedAxis_hyperbolic Γ u g hd
  let P := Classification.conjugator g hg
  have hru : range u.axis = range (conjugateAxis P) := representedAxis_range_eq Γ u g hg hd
  have hP : range (conjugateAxis P) ⊆ frontier C := hru ▸ hu
  obtain ⟨a, ha⟩ := (CoherentLift.source_lift_projection_eq_iff B.surface hc l _ _).mp he
  obtain ⟨r', hr⟩ := hru ▸ mem_range_self (f := u.axis) r
  obtain ⟨t', ht⟩ := hru ▸ mem_range_self (f := u.axis) t
  have heP : a • conjugateAxis P r' = conjugateAxis P t' := by
    rw [hr, ht]
    exact ha
  have hmem := deck_mem_of_boundary_axis_contact B hc l s z hz o ho P hP a r' t' heP
  have hnative : (a : SL(2, ℝ)) ∈ Γ := by
    rw [CarrierNative.inheritedLift_group_eq]
    exact ⟨a, hmem, rfl⟩
  have heN : OrbitSurface.projection Γ (u.axis r) = OrbitSurface.projection Γ (u.axis t) :=
    (OrbitSurface.projection_eq_iff Γ _ _).mpr ⟨⟨a, hnative⟩, ha⟩
  exact CompactCoreBoundary.boundary_axis_congruence Γ C
    (CarrierNative.core_invariant B hc l s z hz) hgeo u hu r t heN

/-- The full actual native boundary period is simple in the ORIGINAL
ambient surface, with no ambient simplicity assumption and no shorter
period substituted. -/
theorem boundary_axis_original_injOn (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (u : PrimitiveAxis (DeckGroup Γ) univ)
    (hu : range u.axis ⊆ frontier C) :
    Set.InjOn (B.surface.project ∘ u.axis) (Ico 0 u.period) :=
  FreeLoops.injOn_Ico_of_period_congruence _ _ u.period_pos
    (boundary_axis_original_congruence B hc l s z hz o ho hgeo u hu)

end WP.V5.Stage1.CoreAmbientBoundary
