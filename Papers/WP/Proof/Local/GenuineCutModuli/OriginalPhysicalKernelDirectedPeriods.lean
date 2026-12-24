import Papers.WP.Proof.Local.GenuineCutModuli.OriginalSingletonKernelFrame

/-! Read the inner cut-tree periods in the oriented physical shores
used by the original Fenchel–Nielsen charts. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource

variable (Γ : SurfaceGroup) {r : ℕ} (a : Fin r → PSLAxis Γ) (hs : IsSimpleCut Γ a)

local notation "V" => Vertex Γ a
local notation "W" i:max => orderedLiftedWall Γ a i 1

include hs in
/-- Frame each genuine fine lifted edge by the two physical shores of
its original singleton cuff, with the same choice of ordering. -/
theorem exists_original_physical_kernel_directed_edges (C : ∀ i, CutSides (a i)) :
    ∃ l right : Fin r → V,
      ∀ i, l i ≠ right i ∧
        (W i).val ⊆ frontier (componentRegion Γ a (l i)) ∧
        (W i).val ⊆ frontier (componentRegion Γ a (right i)) ∧
        original_singleton_cut_collapse Γ a i (l i) =
          actualSingleCutComponentEquiv Γ (a i) (C i).left ∧
        original_singleton_cut_collapse Γ a i (right i) =
          actualSingleCutComponentEquiv Γ (a i) (C i).right := by
  classical
  have hOne (i : Fin r) : ∃ (l right : V), l ≠ right ∧
      (W i).val ⊆ frontier (componentRegion Γ a l) ∧
      (W i).val ⊆ frontier (componentRegion Γ a right) ∧
      original_singleton_cut_collapse Γ a i l = actualSingleCutComponentEquiv Γ (a i) (C i).left ∧
      original_singleton_cut_collapse Γ a i right = actualSingleCutComponentEquiv Γ (a i) (C i).right := by
    obtain ⟨x,y,hne,hX,hY,_⟩ := native_wall_has_adjacent_edge Γ a hs (W i)
    obtain ⟨hDistinct,L,hL,hx,hy⟩ :=
      (original_singleton_cut_collapse_shared_wall Γ a i hs hne (W i) hX hY i 1 rfl).2 rfl
    let A : Fin 1 → PSLAxis Γ := fun _ => a i
    let E := actualSingleCutComponentEquiv Γ (a i)
    let u := E (C i).left
    let v := E (C i).right
    have hSimple : IsSimpleCut Γ A :=
      ⟨fun _ => hs.1 i,fun j k hj => (hj (Subsingleton.elim j k)).elim⟩
    have hUV : u ≠ v := (actual_single_cuff_tree_readout Γ (a i) (C i) (hs.1 i)).2.1.1
    have hWall : L.val = axisWall (a i) := by
      rw [hL]
      simp only [orderedLiftedWall,Subgroup.coe_one,one_smul,image_id',axisWall]
    have hu : L.val ⊆ frontier (componentRegion Γ A u) := by
      rw [hWall,actualSingleCutComponentEquiv_region]
      exact (C i).leftFrontier
    have hv : L.val ⊆ frontier (componentRegion Γ A v) := by
      rw [hWall,actualSingleCutComponentEquiv_region]
      exact (C i).rightFrontier
    rcases same_wall_neighbor_pairs Γ A hSimple L hDistinct hUV hx hy hu hv with h | h
    · exact ⟨x,y,hne,hX,hY,h.1,h.2⟩
    · exact ⟨y,x,hne.symm,hY,hX,h.2,h.1⟩
  choose l right h using hOne
  exact ⟨l,right,h⟩

include hs in
/-- The geometric singleton integer shift produces its exact oriented
period at the chosen original edge and zero directed period elsewhere. -/
theorem exists_original_physical_singleton_periods (C : ∀ i, CutSides (a i))
    (l right : Fin r → V)
    (hEdges : ∀ i, l i ≠ right i ∧
      (W i).val ⊆ frontier (componentRegion Γ a (l i)) ∧
      (W i).val ⊆ frontier (componentRegion Γ a (right i)) ∧
      original_singleton_cut_collapse Γ a i (l i) = actualSingleCutComponentEquiv Γ (a i) (C i).left ∧
      original_singleton_cut_collapse Γ a i (right i) = actualSingleCutComponentEquiv Γ (a i) (C i).right)
    (i : Fin r) (f : MulAut (Deck Γ)) (m : ℤ)
    (hL : ∀ d : FN.componentStabilizer (a i) (C i).left, f d.val = d.val)
    (hR : ∀ d : FN.componentStabilizer (a i) (C i).right,
      f d.val = (a i).deck^m*d.val*((a i).deck^m)⁻¹) :
    ∃ q : V → Deck Γ,
      (∀ v d, d • v = v → f d = q v*d*(q v)⁻¹) ∧
      ∀ j, (q (l j))⁻¹*q (right j) = (a j).deck^(if j = i then m else 0) := by
  classical
  obtain ⟨p,hpL,hpR,hInner,hOther⟩ := exists_original_singleton_integer_kernel_frame
    Γ a i hs (C i) f m hL hR
  refine ⟨p ∘ original_singleton_cut_collapse Γ a i,hInner,fun j => ?_⟩
  by_cases hji : j = i
  · subst j
    simp only [Function.comp_apply,(hEdges i).2.2.2.1,(hEdges i).2.2.2.2,hpL,hpR,
      inv_one,one_mul,ite_true]
  · simpa only [Function.comp_apply,ite_eq_right hji,zpow_zero] using
      hOther (l j) (right j) (hEdges j).1 (W j) (hEdges j).2.1 (hEdges j).2.2.1 j 1 rfl hji

end WP.V5.Local.CutTree
