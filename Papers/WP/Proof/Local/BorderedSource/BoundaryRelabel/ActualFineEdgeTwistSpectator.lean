import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingletonCutCollapse
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffTreeReadout
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberTwistRestriction

/-! Fixed words carried by the original two incident lifts of a marked
waist have unchanged physical length under every other reference twist. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology MulAction
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree
open WP.V5.Local.CoreMarking (physicalLength_conjugate)
open WP.V5.Local.BorderedSource WP.V5.Local.Statements

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  (E : ReferencePants R P g) {L : Fin n → ℝ}

local notation "Γ" => R.val
local notation "A" => E.axis
local notation "B" j:max => (fun _ : Fin 1 => A j)
local notation "C" j:max => original_singleton_cut_collapse Γ A j
local notation "H" j:max => actualSingleCutComponentEquiv Γ (A j)

theorem original_twist_preserves_length_of_singleton_chamber_word
    (j : Fin (pantsDimension g n)) (v : Vertex Γ (B j)) (d : Deck Γ)
    (hd : d • v = v) (rho tau : BorderedWP.MarkedRepresentation P L) (t : ℝ)
    (hTw : BorderedWP.PhysicalTwistRelation E j rho tau t) :
    physicalLength (tau.val.hom d) = physicalLength (rho.val.hom d) := by
  obtain ⟨_, _, _, _, hOrbits, _, _⟩ :=
    actual_single_cuff_tree_readout Γ (A j) (E.sides j) (E.simple j)
  have hSide : ∃ c : Deck Γ,
      c⁻¹*d*c ∈ FN.componentStabilizer (A j) (E.sides j).left ∨
        c⁻¹*d*c ∈ FN.componentStabilizer (A j) (E.sides j).right := by
    rcases hOrbits v with ⟨c,hc⟩ | ⟨c,hc⟩
    · refine ⟨c,Or.inl ?_⟩
      rw [←actualSingleCutComponentEquiv_stabilizer Γ (A j) (E.sides j).left]
      change (c⁻¹*d*c) • (H j) (E.sides j).left = (H j) (E.sides j).left
      rw [mul_smul,mul_smul,hc,hd,←hc,inv_smul_smul]
    · refine ⟨c,Or.inr ?_⟩
      rw [←actualSingleCutComponentEquiv_stabilizer Γ (A j) (E.sides j).right]
      change (c⁻¹*d*c) • (H j) (E.sides j).right = (H j) (E.sides j).right
      rw [mul_smul,mul_smul,hc,hd,←hc,inv_smul_smul]
  obtain ⟨c,hc⟩ := hSide
  have h := original_marked_chamber_side_length_under_physical_twist E j rho tau t hTw (c⁻¹*d*c) hc
  have hLen (r : BorderedWP.MarkedRepresentation P L) :
      physicalLength (r.val.hom (c⁻¹*d*c)) = physicalLength (r.val.hom d) := by
    simpa only [map_mul,map_inv,inv_inv] using
      (physicalLength_conjugate (r.val.hom d) (r.val.hom c)⁻¹)
  exact (hLen tau).symm.trans (h.trans (hLen rho))

private theorem original_fine_edge_collapses_at_spectator
    {i j : Fin (pantsDimension g n)} (hij : i ≠ j) {x y : Vertex Γ A} (hxy : x ≠ y)
    (k : Deck Γ)
    (hx : (originalLiftedWall Γ A i k).val ⊆ frontier (componentRegion Γ A x))
    (hy : (originalLiftedWall Γ A i k).val ⊆ frontier (componentRegion Γ A y)) :
    (C j) x = (C j) y := by
  have hS : IsSimpleCut Γ A := ⟨E.simple,E.disjoint⟩
  exact (original_singleton_cut_collapse_shared_wall Γ A j hS hxy
    (originalLiftedWall Γ A i k) hx hy i k rfl).1 hij

/-- The same actual reduced two-sided word is invariant under all
spectators, since the fine incident lifts collapse to one spectator side. -/
theorem original_spectator_preserves_fine_edge_two_sided_word
    {i j : Fin (pantsDimension g n)} (hij : i ≠ j) {x y : Vertex Γ A} (hxy : x ≠ y)
    (k : Deck Γ)
    (hx : (originalLiftedWall Γ A i k).val ⊆ frontier (componentRegion Γ A x))
    (hy : (originalLiftedWall Γ A i k).val ⊆ frontier (componentRegion Γ A y))
    (u : CutTree.componentStabilizer Γ A x) (v : CutTree.componentStabilizer Γ A y)
    (rho tau : BorderedWP.MarkedRepresentation P L) (t : ℝ)
    (hTw : BorderedWP.PhysicalTwistRelation E j rho tau t) :
    physicalLength (tau.val.hom (u.val*v.val)) = physicalLength (rho.val.hom (u.val*v.val)) := by
  have hC := original_fine_edge_collapses_at_spectator E hij hxy k hx hy
  have hu : u.val • (C j) x = (C j) x :=
    (original_singleton_cut_collapse_equivariant Γ A j u.val x).symm.trans
      (congrArg (C j) u.property)
  have hv : v.val • (C j) y = (C j) y :=
    (original_singleton_cut_collapse_equivariant Γ A j v.val y).symm.trans
      (congrArg (C j) v.property)
  have hFix : (u.val*v.val) • (C j) x = (C j) x := by
    rw [mul_smul,hC,hv,←hC,hu]
  exact original_twist_preserves_length_of_singleton_chamber_word E j ((C j) x) _ hFix rho tau t hTw

/-- A real fine HNN side transition fixes the same collapsed spectator
chamber. Its length on the original marked surface is thus unchanged. -/
theorem original_spectator_preserves_fine_edge_stable_letter
    {i j : Fin (pantsDimension g n)} (hij : i ≠ j) {x y : Vertex Γ A} (hxy : x ≠ y)
    (k : Deck Γ)
    (hx : (originalLiftedWall Γ A i k).val ⊆ frontier (componentRegion Γ A x))
    (hy : (originalLiftedWall Γ A i k).val ⊆ frontier (componentRegion Γ A y))
    (d : Deck Γ) (hd : d • x = y)
    (rho tau : BorderedWP.MarkedRepresentation P L) (t : ℝ)
    (hTw : BorderedWP.PhysicalTwistRelation E j rho tau t) :
    physicalLength (tau.val.hom d) = physicalLength (rho.val.hom d) := by
  have hC := original_fine_edge_collapses_at_spectator E hij hxy k hx hy
  have hFix : d • (C j) x = (C j) x :=
    (original_singleton_cut_collapse_equivariant Γ A j d x).symm.trans
      ((congrArg (C j) hd).trans hC.symm)
  exact original_twist_preserves_length_of_singleton_chamber_word E j ((C j) x) d hFix rho tau t hTw

end WP.V5.BoundaryRelabelProposal
