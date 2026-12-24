import Papers.WP.Proof.Local.GraphOrbits.WholeTrace
import Math.Topology.FiniteIntersectionClusters

noncomputable section
set_option autoImplicit false
universe u v
open Set
open scoped Classical
namespace WP.V5.Local.GraphOrbits
open WP.V5.Local.NativeWordHull

/-- Every genuine finite intersection-chain cluster is clopen in the total
compact family union. Repeated sets/indices are retained by the actual
canonical cluster quotient. -/
theorem finite_cluster_carrier_clopen {I : Type u} [Fintype I] {X : Type v}
    [TopologicalSpace X] [T2Space X] (W : I → Set X) (hW : ∀ i, IsCompact (W i))
    (c : WP.FiniteIntersectionClusters.Cluster W) :
    IsClopen {p : ⋃ i, W i | p.val ∈ WP.FiniteIntersectionClusters.carrier W c} := by
  let O := ⋃ d ∈ Finset.univ.erase c, WP.FiniteIntersectionClusters.carrier W d
  have hO : IsCompact O := (Finset.univ.erase c).isCompact_biUnion fun d _ =>
    WP.FiniteIntersectionClusters.carrier_isCompact W hW d
  have hUnion : WP.FiniteIntersectionClusters.carrier W c ∪ O=⋃ i, W i := by
    rw [←WP.FiniteIntersectionClusters.iUnion_carrier W]
    ext x
    constructor
    · rintro (hx | hx)
      · exact mem_iUnion.mpr ⟨c,hx⟩
      · obtain ⟨d,_hd,hxd⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion.mpr ⟨d,hxd⟩
    · intro hx
      obtain ⟨d,hxd⟩ := mem_iUnion.mp hx
      by_cases hd : d=c
      · exact Or.inl (hd ▸ hxd)
      · exact Or.inr (mem_iUnion₂.mpr ⟨d,Finset.mem_erase.mpr ⟨hd,Finset.mem_univ _⟩,hxd⟩)
  apply compact_partition_image_clopen id continuous_id _ O
    (WP.FiniteIntersectionClusters.carrier_isCompact W hW c) hO
  · simpa only [image_id] using hUnion
  · exact fun _ hx => hx
  · intro x hx hxc
    obtain ⟨d,hd,hxd⟩ := mem_iUnion₂.mp hx
    exact Set.disjoint_left.mp (WP.FiniteIntersectionClusters.carrier_disjoint W
      (Finset.mem_erase.mp hd).1) hxd hxc

end WP.V5.Local.GraphOrbits
