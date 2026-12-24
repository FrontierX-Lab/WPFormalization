import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Chamber
import Papers.WP.Proof.Geometry.ActualCorePrimitivity.InteriorOverlap
import Papers.WP.Proof.Geometry.ActualCarrierNative.Core

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CoreAmbientCut
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open ConvexDomain

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive) (z : ℍ)
  (hz : B.surface.project z ∈ carrier B s)
local notation "C" => CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)
local notation "Γ" => SL2Lift.group (CarrierNative.inheritedLift B hc l s z hz)

/-- No actual ambient translate of the true core frontier can enter the
true core interior. Density of the genuine core interior, together with
own monodromy interior fibers, supplies the subgroup membership. -/
theorem smul_frontier_not_mem_interior (o : ℍ) (ho : o ∈ interior C)
    (a : l.group) (x : ℍ) (hx : x ∈ frontier C) : a • x ∉ interior C := by
  intro hax
  have hxCl : x ∈ closure (interior C) := by
    rw [CoreDoubleSeam.closure_interior_domain C (CoreCover.coreDomain_closed _)
      (CoreCover.coreDomain_convex _) o ho]
    exact (CoreCover.coreDomain_closed _).frontier_subset hx
  have hImage : a • x ∈ closure ((fun y : ℍ => a • y) '' interior C) :=
    mem_closure_image (continuous_const_smul a).continuousAt hxCl
  obtain ⟨y, hyC, w, hw, hwy⟩ := mem_closure_iff_nhds.mp hImage (interior C)
    (isOpen_interior.mem_nhds hax)
  subst y
  have ha := CorePrimitive.deck_mem_of_core_interior_overlap B hc l s z hz a w hw hyC
  have hnative : (a : SL(2, ℝ)) ∈ Γ := by
    rw [CarrierNative.inheritedLift_group_eq]
    exact ⟨a, ha, rfl⟩
  let b : Γ := ⟨a, hnative⟩
  have hxQ : OrbitSurface.projection Γ x ∈ frontier (imageDomain Γ C) := by
    change x ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C)
    rw [preimage_frontier Γ C (CarrierNative.core_invariant B hc l s z hz)]
    exact hx
  have haxF : a • x ∈ frontier C := by
    rw [← preimage_frontier Γ C (CarrierNative.core_invariant B hc l s z hz)]
    change OrbitSurface.projection Γ (b • x) ∈ frontier (imageDomain Γ C)
    rw [OrbitSurface.projection_smul]
    exact hxQ
  exact disjoint_interior_frontier.le_bot ⟨hax, haxF⟩

/-- The full original projected frontier is disjoint from the full
original projected core interior. This retains the literal original
projection and does not identify formal boundary slots. -/
theorem projected_frontier_disjoint_interior (o : ℍ) (ho : o ∈ interior C) :
    Disjoint (B.surface.project '' frontier C) (B.surface.project '' interior C) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨x, hx, hxp⟩ ⟨y, hy, hyp⟩
  obtain ⟨a, ha⟩ := (CoherentLift.source_lift_projection_eq_iff B.surface hc l x y).mp
    (hxp.trans hyp.symm)
  exact smul_frontier_not_mem_interior B hc l s z hz o ho a x hx (ha.symm ▸ hy)

end WP.V5.Stage1.CoreAmbientCut
