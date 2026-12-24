import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteBCFoldCollisions
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteRootGraft
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.Sides

/-! Only the actual fold walls occur on the boundary of the closed
developed finite chamber. Internal atlas seams remain interior. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common OpeningHead GraftDeterministic SideDevelopment VertexRoot
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Brownian.BC.Geometry
open WP.Geometry.HyperbolicGaussBonnet

variable (t : StrictFiniteTree 0) (R : FiniteRealization t.val)

local notation "D" => R.geometry.atlas
local notation "Γ" => actualGroup R.geometry.atlas R.geometry.holonomy

/-- The union of the original closed developed ideal tiles. -/
def bcFiniteDevelopedClosedTiles : Set ℍ :=
  ⋃ v : Vertex (.inl t.val), (fun z : ℍ => (D).chart v • z) '' triangleRegion

private theorem bc_finite_triangle_region_closed : IsClosed triangleRegion :=
  isClosed_closedSemiIdealTriangle _ _ _ _

theorem actual_bc_finite_closed_chamber_eq_closure :
    bcFiniteDevelopedClosedTiles t R = closure (bcFiniteDevelopedTileInteriors t R) := by
  let _ : Finite (Vertex (.inl t.val)) := R.verticesFinite
  have hClosed : IsClosed (bcFiniteDevelopedClosedTiles t R) :=
    isClosed_iUnion_of_finite (fun v => (Homeomorph.smul ((D).chart v)).isClosedMap _
      bc_finite_triangle_region_closed)
  apply Subset.antisymm
  · intro z hz
    obtain ⟨v,w,hw,rfl⟩ := mem_iUnion.mp hz
    exact actual_bc_finite_closed_tile_in_closure t R v w hw
  · apply closure_minimal _ hClosed
    intro z hz
    obtain ⟨v,w,hw,rfl⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨v,w,interior_subset hw,rfl⟩

theorem bc_finite_side_paired_or_fold (v : Vertex (.inl t.val)) (j : Fin 3) :
    (∃ w : Vertex (.inl t.val), ∃ k : Fin 3, Paired (.inl t.val) v j w k) ∨
      (IsLeaf (.inl t.val) v ∧ j ≠ 0) := by
  let e := finiteRootGraftVertexEquiv t.val
  rcases graftSide_paired_or_fold (finiteRootGraft t.val) (e v) j with ⟨w,k,hw⟩ | ⟨hv,hj⟩
  · refine Or.inl ⟨e.symm w,k,(finite_root_graft_paired _ _ _ _ _).mpr ?_⟩
    simpa only [Equiv.apply_symm_apply,e] using hw
  · exact Or.inr ⟨(finite_root_graft_leaf _ _).mp hv,hj⟩

private theorem bc_finite_paired_chart_step (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (h : Paired (.inl t.val) v j w k) :
    (D).chart w = (D).chart v * developingStep j k
      (vertexCentre (.inl t.val) v j + vertexCentre (.inl t.val) w k) := by
  rcases h with h | h
  · exact chart_step D v w j k h
  let c := vertexCentre (.inl t.val) v j + vertexCentre (.inl t.val) w k
  have hReverse (s : ℝ) : (D).chart v • sidePoint j s = (D).chart w • sidePoint k (c-s) := by
    have hEq := (D).edge_match w v k j (c-s) h
    change (D).chart w • sidePoint k (c-s) = (D).chart v • sidePoint j
      (vertexCentre (.inl t.val) w k + vertexCentre (.inl t.val) v j - (c-s)) at hEq
    rw [show vertexCentre (.inl t.val) w k + vertexCentre (.inl t.val) v j - (c-s) = s by
      dsimp only [c]; ring] at hEq
    exact hEq.symm
  have hStep : (D).chart v = (D).chart w * seamMap j k c := by
    apply psl_eq_of_agree_two _ _ (sidePoint j 0) (sidePoint j 1)
      (fun he => zero_ne_one (sidePoint_injective j he))
    · rw [mul_smul,seamMap_smul]
      exact hReverse 0
    · rw [mul_smul,seamMap_smul]
      exact hReverse 1
  change (D).chart w = (D).chart v * developingStep j k c
  rw [hStep,developingStep]
  group

/-- The two original tiles meeting along an internal seam supply an
ordinary open neighborhood within the same finite chamber. -/
theorem actual_bc_finite_paired_seam_interior (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (h : Paired (.inl t.val) v j w k) (s : ℝ) :
    (D).chart v • sidePoint j s ∈ interior (bcFiniteDevelopedClosedTiles t R) := by
  let c := vertexCentre (.inl t.val) v j + vertexCentre (.inl t.val) w k
  obtain ⟨U,hU,hS,hCover⟩ := actual_developed_seam_neighborhood j k c s
  let V := (fun z : ℍ => (D).chart v • z) '' U
  have hV : IsOpen V := (Homeomorph.smul ((D).chart v)).isOpenMap _ hU
  have hSubset : V ⊆ bcFiniteDevelopedClosedTiles t R := by
    rintro _ ⟨z,hz,rfl⟩
    rcases hCover hz with hz | ⟨q,hq,rfl⟩
    · exact mem_iUnion.mpr ⟨v,z,hz,rfl⟩
    · change (D).chart v • (developingStep j k c • q) ∈ _
      rw [←mul_smul,←bc_finite_paired_chart_step t R v w j k h]
      exact mem_iUnion.mpr ⟨w,q,hq,rfl⟩
  exact interior_maximal hSubset hV ⟨sidePoint j s,hS,rfl⟩

/-- Every frontier point of the actual closed chamber comes from a
literal fold wall of an original leaf. -/
theorem actual_bc_finite_frontier_on_original_fold (z : ℍ)
    (hz : z ∈ frontier (bcFiniteDevelopedClosedTiles t R)) :
    ∃ (v : OpeningFoldIndex t.val) (s : ℝ) (k : Fin 3), k ≠ 0 ∧
      z = (D).chart v.val • sidePoint k s := by
  have hClosed : IsClosed (bcFiniteDevelopedClosedTiles t R) := by
    rw [actual_bc_finite_closed_chamber_eq_closure]
    exact isClosed_closure
  have hz' : z ∈ bcFiniteDevelopedClosedTiles t R ∧
      z ∉ interior (bcFiniteDevelopedClosedTiles t R) := by
    simpa only [frontier,hClosed.closure_eq,mem_sdiff] using hz
  obtain ⟨v,q,hQ,rfl⟩ := mem_iUnion.mp hz'.1
  rcases trianglePoint_interior_or_side ⟨q,hQ⟩ with hIn | ⟨j,s,hSide⟩
  · have hOpen : developedTriangleInterior ⊆ interior triangleRegion :=
      interior_maximal developedTriangleInterior_subset isOpen_developedTriangleInterior
    let V := (fun u : ℍ => (D).chart v • u) '' interior triangleRegion
    have hV : IsOpen V := (Homeomorph.smul ((D).chart v)).isOpenMap _ isOpen_interior
    have hSub : V ⊆ bcFiniteDevelopedClosedTiles t R := by
      rintro _ ⟨w,hw,rfl⟩
      exact mem_iUnion.mpr ⟨v,w,interior_subset hw,rfl⟩
    exact (hz'.2 (interior_maximal hSub hV ⟨q,hOpen hIn,rfl⟩)).elim
  · rcases bc_finite_side_paired_or_fold t v j with ⟨w,k,hPair⟩ | ⟨hLeaf,hNon⟩
    · have hInter := actual_bc_finite_paired_seam_interior t R v w j k hPair s
      change sidePoint j s = q at hSide
      rw [hSide] at hInter
      exact (hz'.2 hInter).elim
    · exact ⟨⟨v,hLeaf⟩,s,j,hNon,congrArg ((D).chart v • ·) hSide.symm⟩

end WP.V5.Brownian.BC.FiniteForestGeometry
