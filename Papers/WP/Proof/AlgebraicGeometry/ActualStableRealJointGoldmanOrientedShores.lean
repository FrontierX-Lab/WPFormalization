import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalPeriod
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanOrientedWall

/-! The equivariant chamber bijection respects both named shores. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Shore

open WP WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.Statements WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open WP.V5.Local.CutTree
open WP.Geometry.HyperbolicModel.Axial Uniqueness
open WP.Geometry.HyperbolicModel.FiniteCut (same_strict_sign)

variable {Γ : SurfaceGroup}

theorem normalized_translates {a : PSLAxis Γ} (A : CutSides a) (z : ℍ) :
    (a.deck : PSL2) • (A.normalization • z) =
      A.normalization • (diagonal a.period • z) := by
  obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (a.deck : PSL2)
  have h := WP.Geometry.HyperbolicGaps.Normal.axis_matrix
    (A.normalization⁻¹ * g * A.normalization) a.period (fun t => by
      rw [mul_smul,mul_smul,inv_smul_eq_iff,← A.normalizedAxis,← A.normalizedAxis]
      change (QuotientGroup.mk g : PSL2) • a.axis t = _
      rw [hg,a.translates])
  have h' := h.applied z
  rw [mul_smul,mul_smul,inv_smul_eq_iff] at h'
  rw [← hg]
  exact h'

set_option maxHeartbeats 1400000 in
-- Match the two signed singleton trees on their common ordered base wall.
theorem straightened_shores
    (a b : PSLAxis Γ) (A : CutSides a) (B : CutSides b)
    (ha : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period))
    (hb : InjOn (projection Γ ∘ b.axis) (Ico 0 b.period))
    (f : MulAut (Deck Γ)) (hf : b.deck = f a.deck) (hArea : area Γ univ ≠ ⊤)
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (g : Deck Γ) (z : ℍ), F ((g : PSL2) • z) = (f g : PSL2) • F z) :
    let a₀ := fun _ : Fin 1 => a
    let b₀ := fun _ : Fin 1 => b
    let J := actualSingleCutComponentEquiv Γ a
    let K := actualSingleCutComponentEquiv Γ b
    ∃ E : Vertex Γ a₀ ≃ Vertex Γ b₀,
      (∀ (g : Deck Γ) c, E (componentAction Γ a₀ g c) = componentAction Γ b₀ (f g) (E c)) ∧
      E (J A.left) = K B.left ∧ E (J A.right) = K B.right := by
  intro a₀ b₀ J K
  have hsa : IsSimpleCut Γ a₀ := ⟨fun _ => ha,fun i j h => (h (Subsingleton.elim i j)).elim⟩
  have hsb : IsSimpleCut Γ b₀ := ⟨fun _ => hb,fun i j h => (h (Subsingleton.elim i j)).elim⟩
  obtain ⟨σ,hW⟩ := exists_original_transported_wall_sides Γ Γ a₀ b₀ hsa hsb
    f (fun _ => hf) F hF hAct
  let W := originalTransportedWallEquiv Γ Γ a₀ b₀ hsa hsb f (fun _ => hf)
  let E := originalTransportedChamberEquiv Γ Γ a₀ b₀ hsa hsb 0 W σ hW
  have hWall := originalTransportedChamberEquiv_frontier Γ Γ a₀ b₀ hsa hsb 0 W σ hW
  have hE := originalTransportedChamberEquiv_equivariant Γ Γ a₀ b₀ hsa hsb 0 f (fun _ => hf)
    hArea σ hW
  let Wa := orderedLiftedWall Γ a₀ 0 1
  let Wb := orderedLiftedWall Γ b₀ 0 1
  have hWa : Wa.val = axisWall a := by
    simp only [Wa,orderedLiftedWall,Subgroup.coe_one,one_smul,image_id',axisWall,a₀]
  have hWb : Wb.val = axisWall b := by
    simp only [Wb,orderedLiftedWall,Subgroup.coe_one,one_smul,image_id',axisWall,b₀]
  have hTrans : originalTransportedWallEquiv Γ Γ a₀ b₀ hsa hsb f (fun _ => hf) Wa = Wb := by
    dsimp only [Wa,Wb]
    rw [originalTransportedWallEquiv_ordered,map_one]
  have hFL (c : CutComponent a) (hc : axisWall a ⊆ frontier (FN.componentRegion a c)) :
      Wb.val ⊆ frontier (CutTree.componentRegion Γ b₀ (E (J c))) := by
    rw [←hTrans]
    apply hWall (J c) Wa
    rwa [hWa,actualSingleCutComponentEquiv_region]
  have hFR (c : CutComponent b) (hc : axisWall b ⊆ frontier (FN.componentRegion b c)) :
      Wb.val ⊆ frontier (CutTree.componentRegion Γ b₀ (K c)) := by
    rwa [hWb,actualSingleCutComponentEquiv_region]
  have hNeA : J A.left ≠ J A.right := (actual_single_cuff_tree_readout Γ a A ha).2.1.1
  have hNeB : K B.left ≠ K B.right := (actual_single_cuff_tree_readout Γ b B hb).2.1.1
  have hPair := same_wall_neighbor_pairs Γ b₀ hsb Wb (fun h => hNeA (E.injective h)) hNeB
    (hFL A.left A.leftFrontier) (hFL A.right A.rightFrontier)
    (hFR B.left B.leftFrontier) (hFR B.right B.rightFrontier)
  rcases hPair with h|h
  · exact ⟨E,hE,h⟩
  obtain ⟨x,hx⟩ := ConnectedComponents.surjective_coe A.left
  obtain ⟨y,hy⟩ := ConnectedComponents.surjective_coe B.right
  have hx' : x.val ∈ FN.componentRegion a A.left := ⟨x,hx,rfl⟩
  have hy' : y.val ∈ FN.componentRegion b B.right := ⟨y,hy,rfl⟩
  exfalso
  apply straightened_sign Γ a₀ hsa b₀ hsb hArea 0 f (fun _ => hf) F hF hAct σ hW
    A.normalization B.normalization _ _ (normalized_translates A) (normalized_translates B)
    (J A.left) x.val _ y.val
  · change y.val ∈ CutTree.componentRegion Γ b₀ (E (J A.left))
    rw [h.1]
    exact (actualSingleCutComponentEquiv_region Γ b _).symm ▸ hy'
  · obtain ⟨u,hu,hU⟩ := A.leftSide hx'
    rw [←hU,inv_smul_smul]
    exact hu
  · obtain ⟨u,hu,hU⟩ := B.rightSide hy'
    rw [←hU,inv_smul_smul]
    exact hu
  · exact hWa.trans (congrArg range (show a.axis = conjugateAxis A.normalization from
      funext A.normalizedAxis))
  · exact hWb.trans (congrArg range (show b.axis = conjugateAxis B.normalization from
      funext B.normalizedAxis))
  · exact (actualSingleCutComponentEquiv_region Γ a _).symm ▸ hx'

end Physical.Holonomy.Goldman.Periods.Shore
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
