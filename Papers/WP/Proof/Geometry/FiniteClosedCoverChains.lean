import Papers.WP.Proof.Geometry.PlanarConeLinkBoundary

noncomputable section
open Set
open Relation

namespace WP.Geometry.FiniteClosedCovers

/-- A finite closed cover of a preconnected set has a connected intersection graph
on its nonempty members. This is the finite closed counterpart of Mathlib's open-cover
`IsPreconnected.transGen_of_iUnion`; it does not assume any chain or graph connectivity. -/
theorem transGen_intersections_of_finite_closed_cover {X ι : Type*} [TopologicalSpace X]
    [Finite ι] (s : ι → Set X) (hs : IsPreconnected (⋃ i, s i))
    (hc : ∀ i, IsClosed (s i)) (i j : ι) (hi : (s i).Nonempty) (hj : (s j).Nonempty) :
    TransGen (fun a b => (s a ∩ s b).Nonempty) i j := by
  classical
  by_contra hij
  let S : Set ι := {k | TransGen (fun a b => (s a ∩ s b).Nonempty) i k}
  let U : Set X := ⋃ k ∈ S, s k
  let V : Set X := ⋃ k ∈ Sᶜ, s k
  have hsplit : (⋃ k, s k) = U ∪ V := iSup_split s (· ∈ S)
  have hU : IsClosed U := (Set.toFinite S).isClosed_biUnion (fun k _ => hc k)
  have hV : IsClosed V := (Set.toFinite Sᶜ).isClosed_biUnion (fun k _ => hc k)
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  have hiS : i ∈ S := TransGen.single ⟨a, ha, ha⟩
  have hUne : ((⋃ k, s k) ∩ U).Nonempty :=
    ⟨a, mem_iUnion_of_mem i ha, mem_iUnion₂_of_mem hiS ha⟩
  have hVne : ((⋃ k, s k) ∩ V).Nonempty :=
    ⟨b, mem_iUnion_of_mem j hb, mem_iUnion₂_of_mem hij hb⟩
  obtain ⟨x, _, hxU, hxV⟩ := isPreconnected_closed_iff.mp hs U V hU hV
    hsplit.le hUne hVne
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hxU
  obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.mp hxV
  exact hl (hk.tail ⟨x, hxk, hxl⟩)

end WP.Geometry.FiniteClosedCovers
