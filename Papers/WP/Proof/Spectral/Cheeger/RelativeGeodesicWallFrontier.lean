import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic

/-! The frontier of a coloring cut along collared walls. -/

set_option autoImplicit false

open Set

namespace WP.Spectral.RelativeGeodesic

/-- A two-sided neighborhood of one wall, avoiding all other walls. -/
structure TwoSidedWall {X : Type*} [TopologicalSpace X] (wall carrier : Set X) where
  neighborhood : Set X
  left : Set X
  right : Set X
  open_neighborhood : IsOpen neighborhood
  contains_wall : wall ⊆ neighborhood
  decomposition : neighborhood \ wall = left ∪ right
  left_preconnected : IsPreconnected left
  right_preconnected : IsPreconnected right
  left_avoids : Disjoint left carrier
  right_avoids : Disjoint right carrier
  wall_in_left_closure : wall ⊆ closure left
  wall_in_right_closure : wall ⊆ closure right

private theorem constant_color_of_preconnected {X : Type*} [TopologicalSpace X]
    {side arm : Set X} (hOpen : IsOpen side) (hArm : IsPreconnected arm)
    (hAvoid : Disjoint arm (frontier side)) :
    arm ⊆ side ∨ arm ⊆ (closure side)ᶜ := by
  apply hArm.subset_or_subset hOpen isClosed_closure.isOpen_compl
    (disjoint_left.mpr fun _ hs hc => hc (subset_closure hs))
  intro x hx
  by_cases hs : x ∈ side
  · exact Or.inl hs
  · right
    intro hc
    exact (disjoint_left.mp hAvoid hx) (by
      rw [frontier, hOpen.interior_eq]
      exact ⟨hc, hs⟩)

/-- Along a connected collared wall, one fixed relative side colors each
adjacent strip uniformly. The wall is either retained in full or absent
from the frontier. -/
theorem TwoSidedWall.frontier_dichotomy {X : Type*} [TopologicalSpace X]
    {wall carrier side : Set X} (w : TwoSidedWall wall carrier)
    (hOpen : IsOpen side) (hRegular : interior (closure side) = side)
    (hFrontier : frontier side ⊆ carrier) :
    wall ⊆ frontier side ∨ Disjoint wall (frontier side) := by
  have hLeft := constant_color_of_preconnected hOpen w.left_preconnected
    (w.left_avoids.mono_right hFrontier)
  have hRight := constant_color_of_preconnected hOpen w.right_preconnected
    (w.right_avoids.mono_right hFrontier)
  have hBoth (left right : Set X) (hL : left ⊆ side) (hR : right ⊆ (closure side)ᶜ)
      (hWL : wall ⊆ closure left) (hWR : wall ⊆ closure right) :
      wall ⊆ frontier side := by
    intro x hx
    rw [frontier, hOpen.interior_eq]
    exact ⟨closure_mono hL (hWL hx),
      closure_minimal (hR.trans (compl_subset_compl.mpr subset_closure))
        hOpen.isClosed_compl (hWR hx)⟩
  rcases hLeft with hL | hL <;> rcases hRight with hR | hR
  · right
    have hN : w.neighborhood ⊆ closure side := by
      intro x hx
      by_cases hw : x ∈ wall
      · exact closure_mono hL (w.wall_in_left_closure hw)
      · have ha : x ∈ w.left ∪ w.right := w.decomposition ▸ ⟨hx, hw⟩
        rcases ha with hl | hr
        · exact subset_closure (hL hl)
        · exact subset_closure (hR hr)
    have hInterior : w.neighborhood ⊆ side := by
      rw [← hRegular]
      exact interior_maximal hN w.open_neighborhood
    exact disjoint_left.mpr fun x hx hf => by
      rw [frontier, hOpen.interior_eq] at hf
      exact hf.2 (hInterior (w.contains_wall hx))
  · exact Or.inl (hBoth _ _ hL hR w.wall_in_left_closure w.wall_in_right_closure)
  · exact Or.inl (hBoth _ _ hR hL w.wall_in_right_closure w.wall_in_left_closure)
  · right
    have hN : w.neighborhood ⊆ sideᶜ := by
      intro x hx
      by_cases hw : x ∈ wall
      · exact closure_minimal (hL.trans (compl_subset_compl.mpr subset_closure))
          hOpen.isClosed_compl (w.wall_in_left_closure hw)
      · have ha : x ∈ w.left ∪ w.right := w.decomposition ▸ ⟨hx, hw⟩
        rcases ha with hl | hr
        · exact fun hs => hL hl (subset_closure hs)
        · exact fun hs => hR hr (subset_closure hs)
    have hSide : side ⊆ w.neighborhoodᶜ := fun x hx hn => hN hn hx
    exact disjoint_left.mpr fun x hx hf =>
      closure_minimal hSide w.open_neighborhood.isClosed_compl hf.1 (w.contains_wall hx)

/-- A frontier carried by finitely many disjoint collared walls is exactly
the union of the walls on which the two surviving side labels differ. -/
theorem frontier_eq_biUnion_retained_walls {X : Type*} [TopologicalSpace X]
    {ι : Type*} (family : Finset ι) (wall : ι → Set X) {side : Set X}
    (hOpen : IsOpen side) (hRegular : interior (closure side) = side)
    (hCarried : frontier side ⊆ ⋃ c ∈ family, wall c)
    (hWalls : ∀ c ∈ family, Nonempty (TwoSidedWall (wall c) (⋃ i ∈ family, wall i))) :
    ∃ retained : Finset ι, retained ⊆ family ∧ frontier side = ⋃ c ∈ retained, wall c := by
  classical
  let retained := family.filter (fun c => wall c ⊆ frontier side)
  refine ⟨retained, Finset.filter_subset _ _, Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨c, hc⟩ := mem_iUnion.mp (hCarried hx)
    obtain ⟨hc, hwall⟩ := mem_iUnion.mp hc
    obtain ⟨w⟩ := hWalls c hc
    rcases w.frontier_dichotomy hOpen hRegular hCarried with hRet | hGone
    · exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hc, hRet⟩, hwall⟩⟩
    · exact False.elim (disjoint_left.mp hGone hwall hx)
  · intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨c, hc, hwall⟩ := hx
    exact (Finset.mem_filter.mp hc).2 hwall

end WP.Spectral.RelativeGeodesic
