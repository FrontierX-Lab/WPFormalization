import Papers.WP.Proof.Geometry.ActualRelativeExterior.ComponentIndex

noncomputable section
namespace WP.V5.Stage1.CollarInjectivity
open Set WP.V5.Stage1.RelativeIncidence

/-- Literal membership in the original outside connected component recovers
its ORIGINAL component class, without any new support/cut classification. -/
theorem outsideComponent_member_class {X : Type} [TopologicalSpace X]
    (U : Set X) (c : ConnectedComponents {p : X // p ∉ U}) {p : X}
    (hp : p ∈ outsideComponent U c) :
    ConnectedComponents.mk (⟨p, connectedComponentIn_subset Uᶜ _ hp⟩ : {p : X // p ∉ U}) = c := by
  have hp' := hp
  change p ∈ connectedComponentIn Uᶜ (outsideRepresentative U c).val at hp'
  rw [connectedComponentIn_eq_image (outsideRepresentative U c).property] at hp'
  obtain ⟨q, hq, hqp⟩ := hp'
  have he : q = (⟨p, connectedComponentIn_subset Uᶜ _ hp⟩ : {p : X // p ∉ U}) := Subtype.ext hqp
  have hm : ConnectedComponents.mk q = ConnectedComponents.mk (outsideRepresentative U c) :=
    ConnectedComponents.coe_eq_coe'.mpr hq
  exact (congrArg ConnectedComponents.mk he.symm).trans (hm.trans (outsideRepresentative_spec U c))

theorem outsideComponent_disjoint {X : Type} [TopologicalSpace X]
    (U : Set X) (c d : ConnectedComponents {p : X // p ∉ U}) (hcd : c ≠ d) :
    Disjoint (outsideComponent U c) (outsideComponent U d) := by
  apply disjoint_left.mpr
  intro p hp hq
  exact hcd ((outsideComponent_member_class U c hp).symm.trans (outsideComponent_member_class U d hq))

theorem outsideComponent_subset_compl {X : Type} [TopologicalSpace X]
    (U : Set X) (c : ConnectedComponents {p : X // p ∉ U}) : outsideComponent U c ⊆ Uᶜ :=
  connectedComponentIn_subset Uᶜ _

end WP.V5.Stage1.CollarInjectivity
