import Papers.WP.Proof.Local.CoreCover.CoreHull

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace WP.V5.Local.CoreCover
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.External.ShortSupportingPieceGeometry

/-- A point of an inner closed set lying on the frontier of the outer set
cannot become an interior point of the inner set. -/
theorem frontier_of_mem_closed_subset {X : Type*} [TopologicalSpace X]
    {K C : Set X} (hK : IsClosed K) (hKC : K ⊆ C) {z : X}
    (hzK : z ∈ K) (hzC : z ∈ frontier C) : z ∈ frontier K := by
  rw [frontier, hK.closure_eq]
  exact ⟨hzK, fun hi => hzC.2 (interior_mono hKC hi)⟩

/-- Ambient peripheral AXES pass to the actual convex core of the same
covering subgroup by actual closed-convex containment. -/
theorem axis_frontier_core_of_invariant_convex (H : Subgroup PSL2) (C : Set ℍ)
    (hc : IsClosed C) (hconv : geodesicallyConvex C) (hne : C.Nonempty)
    (hinv : ∀ g : H, ∀ z ∈ C, (g : PSL2) • z ∈ C)
    (g : PSL2) (hg : g ∈ H) (hax : IsAxial g)
    (hfront : axisSet g ⊆ frontier C) : axisSet g ⊆ frontier (coreDomain H) := by
  intro z hz
  exact frontier_of_mem_closed_subset (coreDomain_closed H)
    (coreDomain_subset_invariant_convex H C hc hconv hne hinv)
    (axisSet_subset_core H g hg hax hz) (hfront hz)

end WP.V5.Local.CoreCover
