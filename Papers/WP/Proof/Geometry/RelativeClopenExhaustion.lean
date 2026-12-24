import Mathlib.Topology.Connected.Clopen

open Set Topology

namespace WP.Geometry.HyperbolicDirichlet

/-- A nonempty closed subset locally equal to a preconnected candidate on
an ambient open neighbourhood of itself is the whole candidate. No global
inclusion of the candidate in that neighbourhood is assumed. -/
theorem eq_candidate_of_open_local_equality {X : Type*} [TopologicalSpace X]
    (D P U : Set X) (hD : IsClosed D) (hP : IsPreconnected P) (hU : IsOpen U)
    (hsub : D ⊆ P) (hDU : D ⊆ U) (hlocal : P ∩ U = D) (hne : D.Nonempty) : D = P := by
  let : PreconnectedSpace P := Subtype.preconnectedSpace hP
  have he : (Subtype.val : P → X) ⁻¹' D = (Subtype.val : P → X) ⁻¹' U := by
    ext x
    change x.val ∈ D ↔ x.val ∈ U
    constructor
    · exact fun hx => hDU hx
    · exact fun hx => hlocal ▸ (show x.val ∈ P ∩ U from ⟨x.property, hx⟩)
  have hc : IsClopen ((Subtype.val : P → X) ⁻¹' D) :=
    ⟨hD.preimage continuous_subtype_val, by rw [he]; exact hU.preimage continuous_subtype_val⟩
  obtain ⟨x, hx⟩ := hne
  have hfull := hc.eq_univ ⟨⟨x, hsub hx⟩, hx⟩
  apply subset_antisymm hsub
  intro y hy
  have hm : (⟨y, hy⟩ : P) ∈ (Subtype.val : P → X) ⁻¹' D := by rw [hfull]; trivial
  exact hm

end WP.Geometry.HyperbolicDirichlet
