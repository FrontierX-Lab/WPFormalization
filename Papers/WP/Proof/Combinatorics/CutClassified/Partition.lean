import Papers.WP.Proof.Combinatorics.CarrierFamily.OrbitAdapter

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.CutClassified
open WP.External WP.V5.Stage1.CarrierCut
open scoped BigOperators
variable {n r : ℕ} (D : MulticurveCutData n r)

def degreeOneCaps (U : Finset (Fin D.components)) : Finset (Fin D.components) :=
  (outsideVertices D U).filter (fun v => D.genus v=0 ∧ slotCount D v=1)

def degreeTwoCaps (U : Finset (Fin D.components)) : Finset (Fin D.components) :=
  (outsideVertices D U).filter (fun v => D.genus v=0 ∧ slotCount D v=2)

def stableVertices (U : Finset (Fin D.components)) : Finset (Fin D.components) :=
  (outsideVertices D U).filter (fun v => Stable (D.genus v) (slotCount D v))

lemma one_two_disjoint (U : Finset (Fin D.components)) :
    Disjoint (degreeOneCaps D U) (degreeTwoCaps D U) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v h1 h2
  have h1' := (Finset.mem_filter.mp h1).2.2
  have h2' := (Finset.mem_filter.mp h2).2.2
  omega

lemma caps_stable_disjoint (U : Finset (Fin D.components)) :
    Disjoint (degreeOneCaps D U ∪ degreeTwoCaps D U) (stableVertices D U) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hv hs
  have hst := (Finset.mem_filter.mp hs).2
  unfold Stable at hst
  rcases Finset.mem_union.mp hv with h1 | h2
  · obtain ⟨hg,hk⟩ := (Finset.mem_filter.mp h1).2
    omega
  · obtain ⟨hg,hk⟩ := (Finset.mem_filter.mp h2).2
    omega

/-- The actual source classification is complete. Positive exterior degree
is derived from original connectivity; no classification witness is input. -/
theorem outside_partition (U : Finset (Fin D.components)) (hU : U.Nonempty)
    (hc : D.ConnectedWithin Finset.univ) :
    (degreeOneCaps D U ∪ degreeTwoCaps D U) ∪ stableVertices D U=outsideVertices D U := by
  classical
  ext v
  constructor
  · intro hv
    rcases Finset.mem_union.mp hv with hcap | hs
    · rcases Finset.mem_union.mp hcap with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp h2).1
    · exact (Finset.mem_filter.mp hs).1
  · intro hv
    have hk := outside_slot_positive D U hU hc v hv
    by_cases hg : D.genus v=0
    · by_cases h1 : slotCount D v=1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hg,h1⟩))
      · by_cases h2 : slotCount D v=2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,hg,h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,by unfold Stable;omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,by unfold Stable;omega⟩)

lemma outside_partition_card (U : Finset (Fin D.components)) (hU : U.Nonempty)
    (hc : D.ConnectedWithin Finset.univ) :
    (degreeOneCaps D U).card+(degreeTwoCaps D U).card+(stableVertices D U).card=
      (outsideVertices D U).card := by
  classical
  rw [←Finset.card_union_of_disjoint (one_two_disjoint D U),
    ←Finset.card_union_of_disjoint (caps_stable_disjoint D U),outside_partition D U hU hc]

lemma stable_vertices_nonempty (U : Finset (Fin D.components)) (hU : U.Nonempty)
    (hc : D.ConnectedWithin Finset.univ) (g : ℕ)
    (hEuler : (∑ v, D.genus v)+r+1=g+D.components)
    (hCover : ∀ e : Fin r, D.edgeVertex (e,0) ∈ U ∨ D.edgeVertex (e,1) ∈ U)
    (hLarge : (∑ v ∈ U, D.genus v)+carrierSlots D U<g) :
    (stableVertices D U).Nonempty := by
  obtain ⟨v,hv,hs⟩ := stable_outside_exists D U hU hc g hEuler hCover hLarge
  exact ⟨v,Finset.mem_filter.mpr ⟨hv,hs⟩⟩

end WP.V5.Stage1.CutClassified
