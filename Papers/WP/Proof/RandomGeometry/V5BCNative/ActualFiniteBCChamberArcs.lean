import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteBCChamberBoundary

/-! A connected arc through the original finite chamber stays in it
until it meets a literal fold. Away from folds its chamber lift is unique. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common OpeningHead GraftDeterministic SideDevelopment VertexRoot
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Brownian.BC.Geometry

variable (t : StrictFiniteTree 0) (R : FiniteRealization t.val)

local notation "D" => R.geometry.atlas
local notation "Γ" => actualGroup R.geometry.atlas R.geometry.holonomy

/-- The set of literal developed folds in the original finite chamber. -/
def bcFiniteDevelopedFolds : Set ℍ :=
  {z | ∃ (v : OpeningFoldIndex t.val) (s : ℝ) (j : Fin 3),
    j ≠ 0 ∧ z = (D).chart v.val • sidePoint j s}

/-- A connected set that meets the chamber interior and misses all literal
folds lies in that same interior. -/
theorem actual_bc_finite_connected_arc_in_chamber {S : Set ℍ}
    (hS : IsPreconnected S) (hInt : (S ∩ interior (bcFiniteDevelopedClosedTiles t R)).Nonempty)
    (hAvoid : Disjoint S (bcFiniteDevelopedFolds t R)) :
    S ⊆ interior (bcFiniteDevelopedClosedTiles t R) := by
  let C := bcFiniteDevelopedClosedTiles t R
  have hClosed : IsClosed C := by
    rw [show C = bcFiniteDevelopedClosedTiles t R from rfl,
      actual_bc_finite_closed_chamber_eq_closure]
    exact isClosed_closure
  apply IsPreconnected.subset_left_of_subset_union isOpen_interior hClosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) _ hInt hS
  intro z hZ
  by_cases hz : z ∈ C
  · apply Or.inl
    by_contra hI
    have hF : z ∈ frontier C := ⟨subset_closure hz,hI⟩
    exact disjoint_left.mp hAvoid hZ (actual_bc_finite_frontier_on_original_fold t R z hF)
  · exact Or.inr hz

/-- If the target chamber point misses all literal folds, a deck
collision with another chamber point forces the identity. -/
theorem actual_bc_finite_deck_collision_off_fold (x y : ℍ) (d : Deck Γ)
    (heq : (d : PSL2) • x = y) (hx : x ∈ bcFiniteDevelopedClosedTiles t R)
    (hy : y ∈ bcFiniteDevelopedClosedTiles t R) (hNo : y ∉ bcFiniteDevelopedFolds t R) : d = 1 := by
  rw [actual_bc_finite_closed_chamber_eq_closure] at hx
  obtain ⟨v,q,hQ,rfl⟩ := mem_iUnion.mp hy
  rcases trianglePoint_interior_or_side ⟨q,hQ⟩ with hI | ⟨j,s,hSide⟩
  · have h : q ∈ interior triangleRegion :=
      interior_maximal developedTriangleInterior_subset isOpen_developedTriangleInterior hI
    exact actual_bc_finite_deck_collision_at_tile_interior t R v q h x d heq hx
  · change sidePoint j s = q at hSide
    rcases bc_finite_side_paired_or_fold t v j with ⟨w,k,hPair | hPair⟩ | ⟨hLeaf,hNon⟩
    · rw [← hSide] at heq
      exact actual_bc_finite_deck_collision_at_tree_seam t R v w j k hPair s x d heq hx
    · let u := vertexCentre (.inl t.val) w k + vertexCentre (.inl t.val) v j - s
      have hSide' := (D).edge_match w v k j u hPair
      change (D).chart w • sidePoint k u =
        (D).chart v • sidePoint j (vertexCentre (.inl t.val) w k +
          vertexCentre (.inl t.val) v j - u) at hSide'
      rw [show vertexCentre (.inl t.val) w k + vertexCentre (.inl t.val) v j - u = s by
        unfold u; ring,hSide] at hSide'
      exact actual_bc_finite_deck_collision_at_tree_seam t R w v k j hPair u x d
        (heq.trans hSide'.symm) hx
    · exact (hNo ⟨⟨v,hLeaf⟩,s,j,hNon,congrArg ((D).chart v • ·) hSide.symm⟩).elim

end WP.V5.Brownian.BC.FiniteForestGeometry
