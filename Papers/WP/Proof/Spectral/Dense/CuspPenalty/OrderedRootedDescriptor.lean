import Papers.WP.Proof.Spectral.Dense.CuspPenalty.OrderedRootedShape
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.RootedStarIntegral

/-! Coordinates for (R.6) that use the same three ordered lists for every
actual cut in a sector. Cuff labels and original cusp labels remain named. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical

abbrev OrderedPenaltyBranches (l v w : ℕ) := Fin l ⊕ Fin v ⊕ Fin w

/-- Literal branch slots after the marked centre, in the order used by
the coefficient expression. -/
def orderedPenaltyBranchFin (l v w : ℕ) :
    OrderedPenaltyBranches l v w ≃ Fin ((l+v)+w) :=
  ((Equiv.sumAssoc (Fin l) (Fin v) (Fin w)).symm.trans
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin w)))).trans finSumFinEquiv

def orderedPenaltyVertexFin (l v w : ℕ) :
    Option (OrderedPenaltyBranches l v w) ≃ Fin ((l+v)+w+1) :=
  (Equiv.optionCongr (orderedPenaltyBranchFin l v w)).trans (finSuccEquiv _).symm

@[simp] theorem ordered_penalty_vertex_root (l v w : ℕ) :
    orderedPenaltyVertexFin l v w none = 0 := rfl

@[simp] theorem ordered_penalty_vertex_branch {l v w : ℕ} (b : OrderedPenaltyBranches l v w) :
    orderedPenaltyVertexFin l v w (some b) = (orderedPenaltyBranchFin l v w b).succ := rfl

/-- The common ordered star skeleton with the actual allocation of
each original physical cuff. -/
def orderedPenaltySkeleton {l v w r : ℕ} (f : Fin r → OrderedPenaltyBranches l v w) :
    CutSkeleton r ((l+v)+w+1) where
  edgeVertex s := if s.2=0 then 0 else orderedPenaltyVertexFin l v w (some (f s.1))

theorem ordered_penalty_skeleton_root {l v w r : ℕ}
    (f : Fin r → OrderedPenaltyBranches l v w) (i : Fin r) :
    ∃! b : Fin 2, (orderedPenaltySkeleton f).edgeVertex (i,b)=0 := by
  refine ⟨0,by simp [orderedPenaltySkeleton],?_⟩
  intro b hb
  simpa [orderedPenaltySkeleton] using hb

variable {n r l v w h : ℕ} {θ : ℝ} (D : MulticurveCutData n r)
  (c : PenaltySectorRoots D h l v w θ) (s : PenaltyComplementOrdering D c.val)

private def fixedBranchLabels : PenaltyBranchIndex D c.val ≃ OrderedPenaltyBranches l v w :=
  Equiv.sumCongr (finCongr c.property.2.2.2.1)
    (Equiv.sumCongr (finCongr c.property.2.2.2.2.1) (finCongr c.property.2.2.2.2.2))

/-- The actual branch with the given position within its own ordered
type list. Equal-type cusp-free branches remain separate positions. -/
def orderedPenaltyBranchVertex : OrderedPenaltyBranches l v w ≃ {j : Fin D.components // j ≠ c.val} :=
  (fixedBranchLabels D c).symm.trans (penaltyBranchVertexEquiv D c.val s)

/-- Transfer the original actual vertices into the common named slots. -/
def orderedPenaltyVertices : Fin D.components ≃ Fin ((l+v)+w+1) :=
  ((Equiv.optionSubtypeNe c.val).symm.trans
    (Equiv.optionCongr (orderedPenaltyBranchVertex D c s).symm)).trans (orderedPenaltyVertexFin l v w)

theorem ordered_penalty_vertices_root : orderedPenaltyVertices D c s c.val = 0 := by
  simp [orderedPenaltyVertices,Equiv.optionCongr]

theorem ordered_penalty_vertices_branch (b : {j : Fin D.components // j ≠ c.val}) :
    orderedPenaltyVertices D c s b.val =
      orderedPenaltyVertexFin l v w (some ((orderedPenaltyBranchVertex D c s).symm b)) := by
  simp [orderedPenaltyVertices,b.property,Equiv.optionCongr]

/-- The genuine allocation of each physical cuff to the complementary
branch opposite its unique marked central half-side. -/
def orderedPenaltyEdgeAssignment : Fin r → OrderedPenaltyBranches l v w :=
  fun i => (orderedPenaltyBranchVertex D c s).symm
    ⟨penaltyEdgeBranch D c.val c.property.2.2.1 i,penaltyEdgeBranch_ne D c.val c.property.2.2.1 i⟩

private theorem ordered_flip_zero (i j : Fin 2) :
    (if decide (i≠0) then j.rev else j)=0 ↔ j=i := by
  fin_cases i <;> fin_cases j <;> decide

/-- Canonical realization identifies every physical cuff, original cusp,
and original genus in one common descriptor. -/
def orderedPenaltyRealization : (orderedPenaltySkeleton (orderedPenaltyEdgeAssignment D c s)).Realization D
    where
  vertices := orderedPenaltyVertices D c s
  flip i := decide (penaltyEdgeRootSide D c.val c.property.2.2.1 i ≠ 0)
  edge_eq i b := by
    unfold orderedPenaltySkeleton
    simp only [ordered_flip_zero]
    by_cases hb : b = penaltyEdgeRootSide D c.val c.property.2.2.1 i
    · rw [ite_eq_left hb,hb,penaltyEdgeRootSide_mem,ordered_penalty_vertices_root]
    · rw [ite_eq_right hb,opposite_of_ne _ _ hb]
      exact ordered_penalty_vertices_branch D c s
        ⟨penaltyEdgeBranch D c.val c.property.2.2.1 i,penaltyEdgeBranch_ne D c.val c.property.2.2.1 i⟩

/-- Recover all three branch orders from the coordinate of every actual
vertex, without a choice of representative for an equal-type branch. -/
theorem ordered_penalty_vertices_injective :
    Function.Injective (orderedPenaltyVertices D c) := by
  intro s₁ s₂ hV
  have hB : penaltyBranchVertexEquiv D c.val s₁ = penaltyBranchVertexEquiv D c.val s₂ := by
    have hE : (orderedPenaltyBranchVertex D c s₁).symm =
        (orderedPenaltyBranchVertex D c s₂).symm := by
      ext b
      apply Option.some.inj
      apply (orderedPenaltyVertexFin l v w).injective
      rw [← ordered_penalty_vertices_branch, ← ordered_penalty_vertices_branch,hV]
    have he := congrArg Equiv.symm hE
    apply Equiv.ext
    intro b
    have hh := congrArg (fun U => U (fixedBranchLabels D c b)) he
    simpa [orderedPenaltyBranchVertex] using hh
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have h : s₁.1.symm = s₂.1.symm := by
      apply Equiv.ext
      intro i
      apply Subtype.ext
      exact congrArg (fun B => (B (Sum.inl i)).val) hB
    exact congrArg Equiv.symm h
  · have h : s₁.2.1.symm = s₂.2.1.symm := by
      apply Equiv.ext
      intro i
      apply Subtype.ext
      exact congrArg (fun B => (B (Sum.inr (Sum.inl i))).val) hB
    exact congrArg Equiv.symm h
  · have h : s₁.2.2.symm = s₂.2.2.symm := by
      apply Equiv.ext
      intro i
      apply Subtype.ext
      exact congrArg (fun B => (B (Sum.inr (Sum.inr i))).val) hB
    exact congrArg Equiv.symm h

theorem ordered_penalty_branch_one (i : Fin l) :
    (orderedPenaltyBranchVertex D c s (Sum.inl i)).val ∈ planarOneBoundary D c.val :=
  (s.1.symm ((finCongr c.property.2.2.2.1).symm i)).property

theorem ordered_penalty_branch_two (i : Fin v) :
    (orderedPenaltyBranchVertex D c s (Sum.inr (Sum.inl i))).val ∈ planarTwoBoundaries D c.val :=
  (s.2.1.symm ((finCongr c.property.2.2.2.2.1).symm i)).property

theorem ordered_penalty_branch_positive (i : Fin w) :
    (orderedPenaltyBranchVertex D c s (Sum.inr (Sum.inr i))).val ∈ positiveComplement D c.val :=
  (s.2.2.symm ((finCongr c.property.2.2.2.2.2).symm i)).property

/-- All distinct parallel cuffs are retained in the fiber at their own
complementary branch. -/
theorem ordered_penalty_cuff_fiber_card (b : OrderedPenaltyBranches l v w) :
    Nat.card {i : Fin r // orderedPenaltyEdgeAssignment D c s i = b} =
      CutGraphData.degree D (orderedPenaltyBranchVertex D c s b).val := by
  let V := orderedPenaltyBranchVertex D c s
  have hr (i : Fin r) :
      orderedPenaltyEdgeAssignment D c s i = b ↔
        penaltyEdgeBranch D c.val c.property.2.2.1 i = (V b).val := by
    change (V).symm
      ⟨penaltyEdgeBranch D c.val c.property.2.2.1 i,penaltyEdgeBranch_ne D c.val c.property.2.2.1 i⟩ =
        b ↔ _
    rw [(V).symm_apply_eq,Subtype.ext_iff]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hr)]
  exact penalty_edge_branch_card D c.val c.property.2.2.1 _ (V b).property

/-- Every noncentral component of a connected star occurs at the end of
one of the actual central cuffs. -/
theorem ordered_penalty_cuff_surjective
    (hr : 1 ≤ r) (hD : D.ConnectedWithin Finset.univ) :
    Function.Surjective (orderedPenaltyEdgeAssignment D c s) := by
  intro b
  have hd := CutGraphData.degree_pos D hr hD (orderedPenaltyBranchVertex D c s b).val
  rw [← ordered_penalty_cuff_fiber_card D c s b] at hd
  obtain ⟨i⟩ := (Nat.card_pos_iff.mp hd).1
  exact ⟨i.val,i.property⟩

end WP.V5.DenseGeometry
