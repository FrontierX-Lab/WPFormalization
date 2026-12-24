import Papers.WP.Proof.Spectral.Dense.CuspPenalty.OrderedRootedDescriptor

/-! The full finite family of ordered R.6 descriptions. Original genus,
cusp assignments and all physical edge labels are literal data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators Classical

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical

/-- The named cusp assignment and cuff allocation for a fixed three-type
branch sector. The only free genera are the w nonexceptional branches. -/
structure OrderedRootedCatalogue (g n r l v w : ℕ) where
  genera : Fin w → Fin (g+1)
  cusps : Fin n → Fin ((l+v)+w+1)
  cuffs : Fin r → OrderedPenaltyBranches l v w
  deriving Fintype

namespace OrderedRootedCatalogue

variable {g n r l v w : ℕ}

def genusAt (h : ℕ) (q : Fin w → ℕ) (i : Fin ((l+v)+w+1)) : ℕ :=
  match (orderedPenaltyVertexFin l v w).symm i with
  | none => h
  | some (Sum.inl _) => 0
  | some (Sum.inr (Sum.inl _)) => 0
  | some (Sum.inr (Sum.inr j)) => q j

@[simp] theorem genusAt_root (h : ℕ) (q : Fin w → ℕ) :
    genusAt (l:=l) (v:=v) h q 0 = h := by
  unfold genusAt
  rw [← ordered_penalty_vertex_root l v w,Equiv.symm_apply_apply]

@[simp] theorem genusAt_branch_one (h : ℕ) (q : Fin w → ℕ) (j : Fin l) :
    genusAt (v:=v) h q (orderedPenaltyVertexFin l v w (some (Sum.inl j))) = 0 := by
  simp only [genusAt,Equiv.symm_apply_apply]

@[simp] theorem genusAt_branch_two (h : ℕ) (q : Fin w → ℕ) (j : Fin v) :
    genusAt (l:=l) h q (orderedPenaltyVertexFin l v w (some (Sum.inr (Sum.inl j)))) = 0 := by
  simp only [genusAt,Equiv.symm_apply_apply]

@[simp] theorem genusAt_branch_other (h : ℕ) (q : Fin w → ℕ) (j : Fin w) :
    genusAt (l:=l) (v:=v) h q (orderedPenaltyVertexFin l v w (some (Sum.inr (Sum.inr j)))) = q j := by
  simp only [genusAt,Equiv.symm_apply_apply]

/-- The complete original marked and oriented cut coordinates. The
arbitrary side numbered zero is at the centre, with its reversal
recorded in the matching to an actual cut. -/
def cutData (A : OrderedRootedCatalogue g n r l v w) (h : ℕ) : MulticurveCutData n r :=
  (orderedPenaltySkeleton A.cuffs).cutData (genusAt h (fun j => (A.genera j).val)) A.cusps

theorem cutData_root (A : OrderedRootedCatalogue g n r l v w) (h : ℕ) (i : Fin r) :
    ∃! j : Fin 2, (A.cutData h).edgeVertex (i,j) = (0 : Fin ((l+v)+w+1)) :=
  ordered_penalty_skeleton_root A.cuffs i

variable {h : ℕ} {θ : ℝ} (D : MulticurveCutData n r)
  (c : PenaltySectorRoots D h l v w θ) (s : PenaltyComplementOrdering D c.val)

include c s in
private theorem genus_le_ambient (hr : 1 ≤ r) (hD : D.ConnectedWithin Finset.univ)
    (he : (∑ j, D.genus j)+r+1 = g+D.components) (b : Fin D.components) :
    D.genus b ≤ g := by
  have hCard := Fintype.card_le_of_surjective (orderedPenaltyEdgeAssignment D c s)
    (ordered_penalty_cuff_surjective D c s hr hD)
  have hB : (l+v)+w ≤ r := by
    simpa [Nat.add_assoc] using hCard
  have hC : D.components = (l+v)+w+1 := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (orderedPenaltyVertices D c s)
  have hG : D.genus b ≤ ∑ j : Fin D.components, D.genus j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  omega

/-- Every real rooted order provides one of the finite types of labelled
presentations in (R.6). This assignment makes no new geometric choices. -/
def ofActual (hr : 1 ≤ r) (hD : D.ConnectedWithin Finset.univ)
    (he : (∑ j, D.genus j)+r+1 = g+D.components) :
    OrderedRootedCatalogue g n r l v w where
  genera i := ⟨D.genus (orderedPenaltyBranchVertex D c s (Sum.inr (Sum.inr i))).val,
    Nat.lt_succ_of_le (genus_le_ambient D c s hr hD he _)⟩
  cusps j := orderedPenaltyVertices D c s (D.cuspVertex j)
  cuffs := orderedPenaltyEdgeAssignment D c s

private theorem ofActual_genus (hr : 1 ≤ r) (hD : D.ConnectedWithin Finset.univ)
    (he : (∑ j, D.genus j)+r+1 = g+D.components) (j : Fin D.components) :
    ((ofActual D c s hr hD he).cutData h).genus (orderedPenaltyVertices D c s j) = D.genus j := by
  by_cases hj : j=c.val
  · rw [hj,ordered_penalty_vertices_root]
    change genusAt (l:=l) (v:=v) h (fun i => ((ofActual D c s hr hD he).genera i).val) 0 = D.genus c.val
    exact (genusAt_root (l:=l) (v:=v) h _).trans c.property.1.symm
  · let b := (orderedPenaltyBranchVertex D c s).symm ⟨j,hj⟩
    have hb : (orderedPenaltyBranchVertex D c s b).val = j :=
      congrArg Subtype.val ((orderedPenaltyBranchVertex D c s).apply_symm_apply _)
    have hj' : orderedPenaltyVertices D c s j = orderedPenaltyVertexFin l v w (some b) :=
      ordered_penalty_vertices_branch D c s ⟨j,hj⟩
    rw [hj',← hb]
    change genusAt (l:=l) (v:=v) h (fun i => ((ofActual D c s hr hD he).genera i).val)
      (orderedPenaltyVertexFin l v w (some b)) = D.genus (orderedPenaltyBranchVertex D c s b).val
    rcases b with i|i
    · rw [genusAt_branch_one]
      exact (Finset.mem_filter.mp (ordered_penalty_branch_one D c s i)).2.1.symm
    · rcases i with i|i
      · rw [genusAt_branch_two]
        exact (Finset.mem_filter.mp (ordered_penalty_branch_two D c s i)).2.1.symm
      · rw [genusAt_branch_other]
        rfl

/-- Both actual sides, original cusp labels, the original genus and the
chosen marked centre identify the source with its finite descriptor. -/
def ofActualIsomorphism (hr : 1 ≤ r) (hD : D.ConnectedWithin Finset.univ)
    (he : (∑ j, D.genus j)+r+1 = g+D.components) :
    D.Isomorphism ((ofActual D c s hr hD he).cutData h) where
  vertexEquiv := orderedPenaltyVertices D c s
  flip := (orderedPenaltyRealization D c s).flip
  genus_eq := ofActual_genus D c s hr hD he
  cusp_eq _ := rfl
  edge_eq := (orderedPenaltyRealization D c s).edge_eq

theorem ofActual_root (hr : 1 ≤ r) (hD : D.ConnectedWithin Finset.univ)
    (he : (∑ j, D.genus j)+r+1 = g+D.components) :
    (ofActualIsomorphism D c s hr hD he).vertexEquiv c.val = (0 : Fin ((l+v)+w+1)) :=
  ordered_penalty_vertices_root D c s

end OrderedRootedCatalogue
end WP.V5.DenseGeometry
