import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingletonCutCollapse
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffTreeReadout

/-! The original primitive fine wall determines its two original sides
and the full deck orbit of their ordered incidences. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource

variable (Γ : SurfaceGroup) {m : ℕ} (A : Fin m → PSLAxis Γ) (j : Fin m)
  (D : CutSides (A j))

local notation "B" => (fun _ : Fin 1 => A j)
local notation "C" => original_singleton_cut_collapse Γ A j
local notation "H" => actualSingleCutComponentEquiv Γ (A j)
local notation "V" => Vertex Γ A
local notation "W" => originalLiftedWall Γ A j 1

/-- Align the two innate fine shores at the chosen lift with the given
left and right singleton components, retaining the actual primitive deck fix. -/
theorem actual_fine_retained_wall_has_based_shores (hA : IsSimpleCut Γ A) :
    ∃ x y : V, x ≠ y ∧ (W).val ⊆ frontier (componentRegion Γ A x) ∧
      (W).val ⊆ frontier (componentRegion Γ A y) ∧
      C x = H D.left ∧ C y = H D.right ∧ (A j).deck • x = x ∧ (A j).deck • y = y := by
  obtain ⟨x,y,hne,hX,hY,hSt⟩ := native_wall_has_adjacent_edge Γ A hA W
  obtain ⟨hn,M,hM,hM₀,hM₁⟩ :=
    (original_singleton_cut_collapse_shared_wall Γ A j hA hne W hX hY j 1 rfl).2 rfl
  have hLine : (W).val = axisWall (A j) := by
    change (fun z : ℍ => ((1 : Deck Γ) : PSL2) • z) '' range (A j).axis = range (A j).axis
    simp only [Subgroup.coe_one,one_smul,image_id']
  have hL : M.val ⊆ frontier (componentRegion Γ B (H D.left)) := by
    rw [hM,hLine,actualSingleCutComponentEquiv_region]
    exact D.leftFrontier
  have hR : M.val ⊆ frontier (componentRegion Γ B (H D.right)) := by
    rw [hM,hLine,actualSingleCutComponentEquiv_region]
    exact D.rightFrontier
  have ⟨_,hAdj,_,_,_,_,_⟩ := actual_single_cuff_tree_readout Γ (A j) D (hA.1 j)
  have hSimple : IsSimpleCut Γ B := by
    refine ⟨fun _ => hA.1 j,fun a b h => (h (Subsingleton.elim _ _)).elim⟩
  have hPairs := same_wall_neighbor_pairs Γ B hSimple M hn hAdj.ne hM₀ hM₁ hL hR
  have hDeck : (A j).deck ∈ edgeStabilizer Γ A x y := by
    rw [←hSt,wallStabilizer_eq_primitive_zpowers Γ A W j 1 rfl,one_mul,inv_one,mul_one]
    exact Subgroup.mem_zpowers _
  rcases hPairs with h | h
  · exact ⟨x,y,hne,hX,hY,h.1,h.2,hDeck.1,hDeck.2⟩
  · exact ⟨y,x,hne.symm,hY,hX,h.2,h.1,hDeck.2,hDeck.1⟩

/-- Every retained actual fine wall arises from the same based edge by
an original deck translate, carrying the ordered shores or their reversal. -/
theorem actual_fine_retained_wall_incidence_orbit (hA : IsSimpleCut Γ A) {x₀ y₀ : V}
    (hne₀ : x₀ ≠ y₀) (h₀ : (W).val ⊆ frontier (componentRegion Γ A x₀))
    (h₁ : (W).val ⊆ frontier (componentRegion Γ A y₀))
    {x y : V} (hAdj : (dualGraph Γ A).Adj x y) (hKeep : C x ≠ C y) :
    ∃ d : Deck Γ, ((x = d • x₀ ∧ y = d • y₀) ∨ (x = d • y₀ ∧ y = d • x₀)) := by
  obtain ⟨hne,L,hX,hY⟩ := hAdj
  obtain ⟨i,d,hL⟩ := L.property
  have hji : i = j := Classical.byContradiction fun h => hKeep
    ((original_singleton_cut_collapse_shared_wall Γ A j hA hne L hX hY i d hL).1 h)
  subst i
  have hW : moveWall Γ A d W = L := by
    apply Subtype.ext
    rw [hL]
    change (fun z : ℍ => (d : PSL2) • z) '' ((fun z : ℍ => ((1 : Deck Γ) : PSL2) • z) '' range (A j).axis) = _
    simp only [Subgroup.coe_one,one_smul,image_id']
  have hX₀ := moveWall_frontier Γ A d W h₀
  have hY₀ := moveWall_frontier Γ A d W h₁
  rw [hW] at hX₀ hY₀
  have hne' : (d • x₀) ≠ (d • y₀) := fun he => hne₀ ((componentAction Γ A d).injective he)
  exact ⟨d,same_wall_neighbor_pairs Γ A hA L hne hne' hX hY hX₀ hY₀⟩

#print axioms actual_fine_retained_wall_has_based_shores
#print axioms actual_fine_retained_wall_incidence_orbit

end WP.V5.BoundaryRelabelProposal
