import Mathlib.Topology.Connected.Basic

noncomputable section
universe u
namespace WP.V5.Stage1.SupportMinimal
open Set

/-- A genuine connected subset avoiding the actual frontier of an open
set and meeting it lies wholly inside. No component/model is supplied. -/
theorem preconnected_subset_of_avoids_frontier {X : Type u} [TopologicalSpace X]
    (S U : Set X) (hs : IsPreconnected S) (hu : IsOpen U)
    (havoid : Disjoint S (frontier U)) (hmeet : (S ∩ U).Nonempty) : S ⊆ U := by
  have hcover : S ⊆ U ∪ (closure U)ᶜ := by
    intro x hx
    by_cases hxu : x ∈ U
    · exact Or.inl hxu
    · right
      intro hxc
      have hxf : x ∈ frontier U := by
        rw [frontier, hu.interior_eq]
        exact ⟨hxc, hxu⟩
      exact Set.disjoint_left.mp havoid hx hxf
  have hd : Disjoint U (closure U)ᶜ :=
    Set.disjoint_left.mpr (fun x hx hnot => hnot (subset_closure hx))
  exact hs.subset_left_of_subset_union hu isClosed_closure.isOpen_compl hd hcover hmeet

end WP.V5.Stage1.SupportMinimal
