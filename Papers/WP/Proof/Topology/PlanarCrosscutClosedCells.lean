import Papers.WP.Proof.Topology.PlanarHalfRectangle

noncomputable section
open Metric Set Schoenflies

namespace WP.Topology.PlanarCrosscutClosedCells

abbrev closedRegion (C : Set Plane) : Set Plane := C ∪ inside C

lemma crosscut_subset_closed {C P : Set Plane} {p q : Plane} (h : IsCrosscut C P p q) :
    P ⊆ closedRegion C := by
  intro z hz
  by_cases he : z ∈ ({p,q} : Set Plane)
  · rcases he with rfl | rfl
    · exact Or.inl h.left_mem
    · exact Or.inl h.right_mem
  · exact Or.inr (h.sdiff_subset ⟨hz,he⟩)

lemma closed_partition {C P A B : Set Plane} {p q : Plane}
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A B) :
    closedRegion C = closedRegion (A ∪ P) ∪ closedRegion (B ∪ P) := by
  have hsplit := h.inside_eq_split (fun _ hC => jordan_curve_theorem hC) hcut h.hasArcCollars
  ext z
  constructor
  · rintro (hzC | hzin)
    · rw [← hcut.union_eq] at hzC
      rcases hzC with hzA | hzB
      · exact Or.inl (Or.inl (Or.inl hzA))
      · exact Or.inr (Or.inl (Or.inl hzB))
    · rw [hsplit] at hzin
      rcases hzin with (hzA | hzB) | hzP
      · exact Or.inl (Or.inr hzA)
      · exact Or.inr (Or.inr hzB)
      · exact Or.inl (Or.inl (Or.inr hzP.1))
  · rintro (((hzA | hzP) | hzin) | ((hzB | hzP) | hzin))
    · exact Or.inl (hcut.fst_subset hzA)
    · exact crosscut_subset_closed h hzP
    · exact Or.inr ((h.side_subset (fun _ hC => jordan_curve_theorem hC) hcut hzin).1)
    · exact Or.inl (hcut.snd_subset hzB)
    · exact crosscut_subset_closed h hzP
    · exact Or.inr ((h.side_subset (fun _ hC => jordan_curve_theorem hC) hcut.symm hzin).1)

lemma side_eq_diff_closed_other {C P A B : Set Plane} {p q : Plane}
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A B) :
    inside (B ∪ P) = inside C \ closedRegion (A ∪ P) := by
  ext z
  constructor
  · intro hz
    have hzsub := h.side_subset (fun _ hC => jordan_curve_theorem hC) hcut.symm hz
    refine ⟨hzsub.1,?_⟩
    rintro ((hzA | hzP) | hzinside)
    · exact inside_subset_compl hzsub.1 (hcut.fst_subset hzA)
    · exact hzsub.2 hzP
    · exact Set.disjoint_left.mp (h.disjoint_sides (fun _ hC => jordan_curve_theorem hC) hcut)
        hzinside hz
  · rintro ⟨hzin,hznot⟩
    have hzP : z ∉ P := fun hp => hznot (Or.inl (Or.inr hp))
    have hz := (h.inside_diff_eq (fun _ hC => jordan_curve_theorem hC) hcut h.hasArcCollars) ▸
      (show z ∈ inside C \ P from ⟨hzin,hzP⟩)
    rcases hz with hz | hz
    · exact False.elim (hznot (Or.inr hz))
    · exact hz

lemma side_notMem_other_boundary {C P A B : Set Plane} {p q z : Plane}
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A B)
    (hz : z ∈ inside (A ∪ P)) : z ∉ B ∪ P := by
  have hzsub := h.side_subset (fun _ hC => jordan_curve_theorem hC) hcut hz
  rintro (hzB | hzP)
  · exact inside_subset_compl hzsub.1 (hcut.snd_subset hzB)
  · exact hzsub.2 hzP

lemma closed_sides_inter {C P A B : Set Plane} {p q : Plane}
    (h : IsCrosscut C P p q) (hcut : IsCutPair C p q A B) :
    closedRegion (A ∪ P) ∩ closedRegion (B ∪ P) = P := by
  apply Set.Subset.antisymm
  · rintro z ⟨hzA,hzB⟩
    rcases hzA with (hzA | hzP) | hzInA
    · rcases hzB with (hzB | hzP) | hzInB
      · have hz : z ∈ ({p,q} : Set Plane) := by
          rw [← hcut.inter_eq]
          exact ⟨hzA,hzB⟩
        rcases hz with rfl | rfl
        · exact h.arc.left_mem
        · exact h.arc.right_mem
      · exact hzP
      · exact False.elim (side_notMem_other_boundary h hcut.symm hzInB (Or.inl hzA))
    · exact hzP
    · rcases hzB with hzB | hzInB
      · exact False.elim (side_notMem_other_boundary h hcut hzInA hzB)
      · exact False.elim (Set.disjoint_left.mp
          (h.disjoint_sides (fun _ hC => jordan_curve_theorem hC) hcut) hzInA hzInB)
  · intro z hz
    exact ⟨Or.inl (Or.inr hz),Or.inl (Or.inr hz)⟩

end WP.Topology.PlanarCrosscutClosedCells
