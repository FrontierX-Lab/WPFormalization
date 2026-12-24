import Math.Topology.FiniteIntersectionClusters
import Mathlib.Topology.Connected.Basic

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v
open Set
open scoped Classical
namespace WP.V5.Stage1.EnclosingRecord
open WP.FiniteIntersectionClusters

/-- A finite compact family with connected total union has ONE actual
intersection cluster; no bound, realization or class-count premise. -/
theorem compact_family_cluster_unique {I : Type u} [Fintype I]
    {X : Type v} [TopologicalSpace X] [T2Space X]
    (W : I→Set X) (hne : ∀i,(W i).Nonempty) (hcmp : ∀i,IsCompact (W i))
    (hpre : IsPreconnected (⋃i,W i)) (c d : Cluster W) :c=d :=by
  by_contra hcd
  let V:=⋃e∈Finset.univ.erase c,carrier W e
  have hA : IsClosed (carrier W c):=(carrier_isCompact W hcmp c).isClosed
  have hV : IsClosed V:=((Finset.univ.erase c).isCompact_biUnion
    (fun e _=>carrier_isCompact W hcmp e)).isClosed
  have hsub (e : Cluster W) : carrier W e⊆⋃i,W i:=by
    intro p hp
    obtain ⟨i,_hi,hpi⟩:=mem_iUnion₂.mp hp
    exact mem_iUnion.mpr ⟨i,hpi⟩
  have hcover : (⋃i,W i)⊆carrier W c∪V:=by
    intro p hp
    obtain ⟨i,hpi⟩:=mem_iUnion.mp hp
    by_cases he : cluster W i=c
    · exact Or.inl (he ▸ subset_carrier W i hpi)
    · exact Or.inr (mem_iUnion₂.mpr ⟨cluster W i,Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩,
        subset_carrier W i hpi⟩)
  obtain ⟨p,hp⟩:=carrier_nonempty W hne c
  obtain ⟨q,hq⟩:=carrier_nonempty W hne d
  have hmeet := (isPreconnected_closed_iff.mp hpre) (carrier W c) V hA hV hcover
    ⟨p,hsub c hp,hp⟩ ⟨q,hsub d hq,mem_iUnion₂.mpr
      ⟨d,Finset.mem_erase.mpr ⟨(fun he=>hcd he.symm),Finset.mem_univ _⟩,hq⟩⟩
  obtain ⟨x,_hx,hxc,hxV⟩:=hmeet
  obtain ⟨e,he,hxe⟩:=mem_iUnion₂.mp hxV
  exact Set.disjoint_left.mp (carrier_disjoint W (fun heq=>(Finset.mem_erase.mp he).1 heq.symm)) hxc hxe

end WP.V5.Stage1.EnclosingRecord
