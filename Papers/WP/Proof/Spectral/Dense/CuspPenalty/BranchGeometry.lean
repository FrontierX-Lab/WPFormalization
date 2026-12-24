import Papers.WP.Proof.Spectral.Dense.CuspPenalty.BranchAssignments

/-! The original edge labels and the orderings of their actual branches. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open scoped BigOperators Classical

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical

theorem opposite_of_ne (a b : Fin 2) (h : b≠a) : b=a.rev := by
  fin_cases a <;> fin_cases b <;> first | exact False.elim (h rfl) | decide

variable {n r : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (hc : ∀ e : Fin r, ∃! b : Fin 2, D.edgeVertex (e,b)=c)

/-- Which side of a literal edge lies in the marked central component. -/
def penaltyEdgeRootSide (e : Fin r) : Fin 2 := Classical.choose (hc e)

theorem penaltyEdgeRootSide_mem (e : Fin r) :
    D.edgeVertex (e,penaltyEdgeRootSide D c hc e)=c := (Classical.choose_spec (hc e)).1

/-- The actual complementary point at the opposite side of one of the
marked central component's physical cuffs. -/
def penaltyEdgeBranch (e : Fin r) : Fin D.components :=
  D.edgeVertex (e,(penaltyEdgeRootSide D c hc e).rev)

theorem penaltyEdgeBranch_ne (e : Fin r) : penaltyEdgeBranch D c hc e≠c := by
  intro h
  have he := (Classical.choose_spec (hc e)).2 (penaltyEdgeRootSide D c hc e).rev h
  have hn (i : Fin 2) : i.rev≠i := by fin_cases i <;> decide
  exact hn _ he

private def penaltyEdgeBranchIncidenceEquiv (b : Fin D.components) (hb : b≠c) :
    {e : Fin r // penaltyEdgeBranch D c hc e=b} ≃ {i : Fin r × Fin 2 // D.edgeVertex i=b} where
  toFun e := ⟨(e.val,(penaltyEdgeRootSide D c hc e.val).rev),e.property⟩
  invFun i := ⟨i.val.1,by
    have hside : i.val.2≠penaltyEdgeRootSide D c hc i.val.1 := by
      intro h
      apply hb
      have hi := i.property
      rcases i with ⟨⟨e,k⟩,hbk⟩
      dsimp only at h hi ⊢
      exact (h ▸ hi).symm.trans (penaltyEdgeRootSide_mem D c hc e)
    have he := opposite_of_ne (penaltyEdgeRootSide D c hc i.val.1) i.val.2 hside
    unfold penaltyEdgeBranch
    rw [←he]
    exact i.property⟩
  left_inv e := Subtype.ext rfl
  right_inv i := by
    apply Subtype.ext
    change (i.val.1,(penaltyEdgeRootSide D c hc i.val.1).rev)=i.val
    apply Prod.ext
    · rfl
    · symm
      apply opposite_of_ne
      intro h
      apply hb
      have hi := i.property
      rcases i with ⟨⟨e,k⟩,hbk⟩
      dsimp only at h hi ⊢
      exact (h ▸ hi).symm.trans (penaltyEdgeRootSide_mem D c hc e)

theorem penalty_edge_branch_card (b : Fin D.components) (hb : b≠c) :
    Nat.card {e : Fin r // penaltyEdgeBranch D c hc e=b}=CutGraphData.degree D b := by
  rw [Nat.card_congr (penaltyEdgeBranchIncidenceEquiv D c hc b hb),Nat.card_eq_fintype_card]
  rfl

variable (o : PenaltyComplementOrdering D c)

private def branchVertexOfIndex : PenaltyBranchIndex D c → Fin D.components :=
  Sum.elim (fun i => (o.1.symm i).val) (Sum.elim (fun i => (o.2.1.symm i).val) (fun i => (o.2.2.symm i).val))

private theorem penaltyOne_complement {j : Fin D.components} (hj : j ∈ planarOneBoundary D c) : j≠c :=
  fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1 h

private theorem penaltyTwo_complement {j : Fin D.components} (hj : j ∈ planarTwoBoundaries D c) : j≠c :=
  fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1 h

private theorem penaltyPositive_complement {j : Fin D.components} (hj : j ∈ positiveComplement D c) : j≠c :=
  fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).1).1 h

private theorem penaltyOne_not_two {j : Fin D.components} (hj : j ∈ planarOneBoundary D c) :
    j ∉ planarTwoBoundaries D c := by
  intro hj'
  have h := (Finset.mem_filter.mp hj).2.2
  have h' := (Finset.mem_filter.mp hj').2.2
  omega

private theorem penaltyPositive_not_one {j : Fin D.components} (hj : j ∈ positiveComplement D c) :
    j ∉ planarOneBoundary D c := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).2

private theorem penaltyPositive_not_two {j : Fin D.components} (hj : j ∈ positiveComplement D c) :
    j ∉ planarTwoBoundaries D c := (Finset.mem_sdiff.mp hj).2

private theorem branchVertexOfIndex_ne (i : PenaltyBranchIndex D c) : branchVertexOfIndex D c o i≠c := by
  rcases i with i | i
  · exact penaltyOne_complement D c (o.1.symm i).property
  rcases i with i | i
  · exact penaltyTwo_complement D c (o.2.1.symm i).property
  · exact penaltyPositive_complement D c (o.2.2.symm i).property

/-- The ordered branch indices are the actual vertices of this cut away
from its marked root. Repeated-type branches remain different vertices. -/
def penaltyBranchVertexEquiv : PenaltyBranchIndex D c ≃ {j : Fin D.components // j≠c} where
  toFun i := ⟨branchVertexOfIndex D c o i,branchVertexOfIndex_ne D c o i⟩
  invFun j := if h₁ : j.val ∈ planarOneBoundary D c then Sum.inl (o.1 ⟨j.val,h₁⟩)
    else if h₂ : j.val ∈ planarTwoBoundaries D c then Sum.inr (Sum.inl (o.2.1 ⟨j.val,h₂⟩))
    else Sum.inr (Sum.inr (o.2.2 ⟨j.val,Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨j.property,Finset.mem_univ _⟩,h₁⟩,h₂⟩⟩))
  left_inv i := by
    dsimp only
    rcases i with i | i
    · have h : branchVertexOfIndex D c o (Sum.inl i) ∈ planarOneBoundary D c := (o.1.symm i).property
      rw [dite_eq_left h]
      simp only [branchVertexOfIndex,Sum.elim_inl,Subtype.coe_eta,Equiv.apply_symm_apply]
    rcases i with i | i
    · have h : branchVertexOfIndex D c o (Sum.inr (Sum.inl i)) ∈ planarTwoBoundaries D c := (o.2.1.symm i).property
      have hn : branchVertexOfIndex D c o (Sum.inr (Sum.inl i)) ∉ planarOneBoundary D c :=
        fun h' => penaltyOne_not_two D c h' h
      rw [dite_eq_right hn,dite_eq_left h]
      simp only [branchVertexOfIndex,Sum.elim_inr,Sum.elim_inl,Subtype.coe_eta,Equiv.apply_symm_apply]
    · have h : branchVertexOfIndex D c o (Sum.inr (Sum.inr i)) ∈ positiveComplement D c := (o.2.2.symm i).property
      rw [dite_eq_right (penaltyPositive_not_one D c h),dite_eq_right (penaltyPositive_not_two D c h)]
      simp only [branchVertexOfIndex,Sum.elim_inr,Subtype.coe_eta,Equiv.apply_symm_apply]
  right_inv j := by
    dsimp only
    split_ifs with h₁ h₂
    · apply Subtype.ext
      simp only [branchVertexOfIndex,Sum.elim_inl,Equiv.symm_apply_apply]
    · apply Subtype.ext
      simp only [branchVertexOfIndex,Sum.elim_inr,Sum.elim_inl,Equiv.symm_apply_apply]
    · apply Subtype.ext
      simp only [branchVertexOfIndex,Sum.elim_inr,Equiv.symm_apply_apply]

/-- The canonical order of the cut's actual three classes of branches. -/
def canonicalPenaltyComplementOrdering : PenaltyComplementOrdering D c :=
  ⟨(planarOneBoundary D c).equivFin,(planarTwoBoundaries D c).equivFin,(positiveComplement D c).equivFin⟩

private theorem canonical_penalty_branch_degree (i : PenaltyBranchIndex D c) :
    CutGraphData.degree D ((penaltyBranchVertexEquiv D c (canonicalPenaltyComplementOrdering D c)) i).val =
      penaltyBranchDegree D c i := by
  rcases i with i | i
  · exact (Finset.mem_filter.mp ((planarOneBoundary D c).equivFin.symm i).property).2.2
  rcases i with i | i
  · exact (Finset.mem_filter.mp ((planarTwoBoundaries D c).equivFin.symm i).property).2.2
  · rfl

/-- The original physical cut itself supplies one of the cuff assignments
counted by the allocation formula, without identifying parallel cuffs. -/
def actualPenaltyCuffAssignment : CuffAssignments r (penaltyBranchDegree D c) := by
  let E := penaltyBranchVertexEquiv D c (canonicalPenaltyComplementOrdering D c)
  let F := fun e : Fin r => E.symm ⟨penaltyEdgeBranch D c hc e,penaltyEdgeBranch_ne D c hc e⟩
  refine ⟨F,?_⟩
  intro i
  have he (e : Fin r) : F e=i ↔ penaltyEdgeBranch D c hc e=(E i).val := by
    constructor
    · intro h
      have heq := congrArg E h
      change E (E.symm ⟨penaltyEdgeBranch D c hc e,penaltyEdgeBranch_ne D c hc e⟩) = E i at heq
      rw [Equiv.apply_symm_apply] at heq
      exact congrArg Subtype.val heq
    · intro h
      apply E.injective
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext h
  rw [Nat.card_congr (Equiv.subtypeEquivRight he),penalty_edge_branch_card D c hc _ (E i).property]
  exact canonical_penalty_branch_degree D c i

end WP.V5.DenseGeometry
