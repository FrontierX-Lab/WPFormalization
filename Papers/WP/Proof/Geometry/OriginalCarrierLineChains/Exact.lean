import Papers.WP.Proof.Geometry.OriginalCarrierLineChains.OriginalLifts
import Papers.WP.Proof.Geometry.ActualCarrierChains.Topology

noncomputable section
universe u v
open scoped UpperHalfPlane
namespace WP.V5.Stage1.OriginalChains
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local.ClusterHulls

/-- Exact original B,hc,s,ConnectedComponents header. Distinct actual
source axes are locally finite by proper_orbit and actual period reduction;
the connected-component union therefore has finite intersection chains.
No SL lift, local path connectedness or covering dictionary is assumed. -/
theorem componentLines_intersectionConnected (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (s : Finset B.curves.Primitive)
    (c : ConnectedComponents (B.surface.project ⁻¹' carrier B s)) :
    IntersectionConnected (componentLines B s c) := by
  have hUnion : (⋃ L : componentLines B s c, L.val) = liftedCarrierComponent B s c := by
    simpa only [lineUnion, iUnion_subtype] using lineUnion_componentLines B s hc c
  have hPre : IsPreconnected (liftedCarrierComponent B s c) := by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    have he : liftedCarrierComponent B s (ConnectedComponents.mk p) =
        connectedComponentIn (B.surface.project ⁻¹' carrier B s) p.val := by
      rw [connectedComponentIn_eq_image p.property]
      ext w
      constructor
      · rintro ⟨hw, he⟩
        exact ⟨⟨w, hw⟩, ConnectedComponents.coe_eq_coe'.mp he, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.property, ConnectedComponents.coe_eq_coe'.mpr hw⟩
    rw [he]
    exact isPreconnected_connectedComponentIn
  have hClosed (L : componentLines B s c) : IsClosed L.val := by
    obtain ⟨a, ha, he⟩ := componentLines_are_lines B s c L.val L.property
    rw [← he]
    exact ha.isClosedEmbedding.isClosed_range
  have hNonempty (L : componentLines B s c) : L.val.Nonempty := by
    obtain ⟨a, _, he⟩ := componentLines_are_lines B s c L.val L.property
    exact ⟨a 0, he ▸ mem_range_self 0⟩
  intro L hL K hK
  have hChain := CarrierChains.finite_intersection_chains_of_locallyFinite_closed
    (fun M : componentLines B s c => M.val) (componentLines_locallyFinite B s c)
    hClosed hNonempty (by rw [hUnion]; exact hPre) ⟨L, hL⟩ ⟨K, hK⟩
  exact Relation.ReflTransGen.lift
    (r := fun U V : componentLines B s c => (U.val ∩ V.val).Nonempty)
    (fun U : componentLines B s c => U.val)
    (by intro U V hUV; exact ⟨U.property, V.property, hUV⟩) _ _ hChain

end WP.V5.Stage1.OriginalChains
