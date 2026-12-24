import Papers.WP.Proof.Local.GraphOrbits.Clusters
import Mathlib.Topology.Connected.Clopen

noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Stage1.ConnectedCarrier
open Set WP.FiniteIntersectionClusters

/-- Connectedness of the actual finite compact union forces its original
intersection-chain catalogue to be one whole block, retaining all indices. -/
theorem connected_finite_family_members_univ {I : Type u} [Fintype I] {X : Type v}
    [TopologicalSpace X] [T2Space X] (W : I → Set X)
    (hcompact : ∀ i, IsCompact (W i)) (hne : ∀ i, (W i).Nonempty)
    (hconn : IsPreconnected (⋃ i, W i)) (c : Cluster W) : members W c=Finset.univ := by
  classical
  let : PreconnectedSpace (⋃ i, W i) := Subtype.preconnectedSpace hconn
  have hcl := WP.V5.Local.GraphOrbits.finite_cluster_carrier_clopen W hcompact c
  have hnon : {p : ⋃ i, W i | p.val ∈ carrier W c}.Nonempty := by
    obtain ⟨i,hi⟩ := members_nonempty W c
    obtain ⟨x,hx⟩ := hne i
    exact ⟨⟨x,mem_iUnion.mpr ⟨i,hx⟩⟩,mem_iUnion₂.mpr ⟨i,hi,hx⟩⟩
  have hall := hcl.eq_univ hnon
  apply Finset.eq_univ_of_forall
  intro i
  apply (mem_members W c i).mpr
  obtain ⟨x,hx⟩ := hne i
  have hxc : x ∈ carrier W c := by
    have : (⟨x,mem_iUnion.mpr ⟨i,hx⟩⟩ : ⋃ i, W i) ∈
        {p : ⋃ i, W i | p.val ∈ carrier W c} := by rw [hall];trivial
    exact this
  by_contra hn
  exact Set.disjoint_left.mp (carrier_disjoint W hn) (subset_carrier W i hx) hxc

end WP.V5.Stage1.ConnectedCarrier
