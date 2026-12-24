import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFineEdgeTwistSpectator
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualAxisCrossingStableLetter

/-! A loop in the original pants cut supplies an actual HNN letter in the
correctly oriented singleton cut and in the same original marking. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology MulAction
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource WP.V5.Local.Statements

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  (E : ReferencePants R P g)

local notation "Γ" => R.val
local notation "A" => E.axis
local notation "B" i:max => (fun _ : Fin 1 => A i)
local notation "C" i:max => original_singleton_cut_collapse Γ A i
local notation "H" i:max => actualSingleCutComponentEquiv Γ (A i)
local notation "wall" i:max => (originalLiftedWall Γ A i 1)

private theorem original_fine_edge_maps_to_named_sides
    (i : Fin (pantsDimension g n)) {x y : Vertex Γ A} (hxy : x ≠ y)
    (hx : (wall i).val ⊆ frontier (componentRegion Γ A x))
    (hy : (wall i).val ⊆ frontier (componentRegion Γ A y)) :
    ((C i) x = (H i) (E.sides i).left ∧ (C i) y = (H i) (E.sides i).right) ∨
    ((C i) y = (H i) (E.sides i).left ∧ (C i) x = (H i) (E.sides i).right) := by
  have hS : IsSimpleCut Γ A := ⟨E.simple,E.disjoint⟩
  have hB : IsSimpleCut Γ (B i) :=
    ⟨fun _ => E.simple i,fun u v h => (h (Subsingleton.elim u v)).elim⟩
  obtain ⟨hn,W,hW,hX,hY⟩ := (original_singleton_cut_collapse_shared_wall Γ A i hS hxy
    (wall i) hx hy i 1 rfl).2 rfl
  have hW₀ : W.val = axisWall (A i) := by
    rw [hW]
    simp [originalLiftedWall,axisWall]
  have hL : W.val ⊆ frontier (componentRegion Γ (B i) ((H i) (E.sides i).left)) := by
    rw [hW₀,actualSingleCutComponentEquiv_region]
    exact (E.sides i).leftFrontier
  have hR : W.val ⊆ frontier (componentRegion Γ (B i) ((H i) (E.sides i).right)) := by
    rw [hW₀,actualSingleCutComponentEquiv_region]
    exact (E.sides i).rightFrontier
  obtain ⟨_,hLR,_,_,_,_,_⟩ := actual_single_cuff_tree_readout Γ (A i) (E.sides i) (E.simple i)
  rcases same_wall_neighbor_pairs Γ (B i) hB W hn hLR.1 hX hY hL hR with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.2,h.1⟩

private theorem original_fine_edge_letter_of_ordered_sides
    (i : Fin (pantsDimension g n)) {x y : Vertex Γ A}
    (hx : (C i) x = (H i) (E.sides i).left)
    (hy : (C i) y = (H i) (E.sides i).right) (d : Deck Γ) (hd : d • x = y) :
    ∃ S : NonseparatingSides (E.sides i), S.stableLetter = d := by
  obtain ⟨z,hz⟩ := componentRegion_nonempty Γ A x
  have hZ := original_singleton_cut_collapse_region Γ A i x hz
  rw [hx,actualSingleCutComponentEquiv_region] at hZ
  have hDz : (d : PSL2) • z ∈ componentRegion Γ A y := by
    rw [←hd]
    change (d : PSL2) • z ∈ componentRegion Γ A (componentAction Γ A d x)
    rw [CutTree.componentRegion_move]
    exact mem_image_of_mem _ hz
  have hY := original_singleton_cut_collapse_region Γ A i y hDz
  rw [hy,actualSingleCutComponentEquiv_region] at hY
  exact actual_nonsplitting_sides_with_crossing_deck (E.sides i) d z hZ hY

/-- A fine self-pairing supplies a single fixed actual HNN word, preserving
its physical length under every other original twist. -/
theorem original_fine_loop_edge_has_stable_length_tracer
    (i : Fin (pantsDimension g n)) {x y : Vertex Γ A} (hxy : x ≠ y)
    (hx : (wall i).val ⊆ frontier (componentRegion Γ A x))
    (hy : (wall i).val ⊆ frontier (componentRegion Γ A y))
    (hLoop : downstairsComponent Γ A x = downstairsComponent Γ A y) :
    ∃ S : NonseparatingSides (E.sides i),
      ∀ (j : Fin (pantsDimension g n)), i ≠ j → ∀ {L : Fin n → ℝ}
        (rho tau : BorderedWP.MarkedRepresentation P L) (t : ℝ),
        BorderedWP.PhysicalTwistRelation E j rho tau t →
        physicalLength (tau.val.hom S.stableLetter) = physicalLength (rho.val.hom S.stableLetter) := by
  have hS : IsSimpleCut Γ A := ⟨E.simple,E.disjoint⟩
  obtain ⟨d,hd⟩ := (CutTree.Classical.downstairs_component_orbit Γ A hS x y).mp hLoop
  rcases original_fine_edge_maps_to_named_sides E i hxy hx hy with ⟨hX,hY⟩ | ⟨hY,hX⟩
  · obtain ⟨S,hS⟩ := original_fine_edge_letter_of_ordered_sides E i hX hY d hd
    refine ⟨S,fun j hij L rho tau t ht => ?_⟩
    rw [hS]
    exact original_spectator_preserves_fine_edge_stable_letter E hij hxy 1 hx hy d hd rho tau t ht
  · have hd' : d⁻¹ • y = x := by
      have he : d • x = y := hd
      rw [←he,inv_smul_smul]
    obtain ⟨S,hS⟩ := original_fine_edge_letter_of_ordered_sides E i hY hX d⁻¹ hd'
    refine ⟨S,fun j hij L rho tau t ht => ?_⟩
    rw [hS]
    exact original_spectator_preserves_fine_edge_stable_letter E hij hxy.symm 1 hy hx d⁻¹ hd' rho tau t ht

end WP.V5.BoundaryRelabelProposal
