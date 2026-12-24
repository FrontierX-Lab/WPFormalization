import Papers.WP.Proof.Spectral.Dense.CuspPenalty.BranchGeometry
import Papers.WP.Proof.Local.ConnectedCutIndex.Weights

/-! The actual rooted star presentation used in (R.6). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped BigOperators Classical ENNReal

universe u v w z

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical WP.V5.MatchingNormalization WP.V5.ConnectedIndex

variable {n r : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (hc : ∀ e : Fin r, ∃! b : Fin 2, D.edgeVertex (e,b)=c)
  (s : PenaltyComplementOrdering D c)

private abbrev branchCoordinates := Option (PenaltyBranchIndex D c)

private def fromBranchCoordinates : branchCoordinates D c ≃ Fin D.components :=
  (Equiv.optionCongr (penaltyBranchVertexEquiv D c s)).trans (Equiv.optionSubtypeNe c)

private def branchCoordinatesFin : branchCoordinates D c ≃ Fin (Fintype.card (branchCoordinates D c)) :=
  Fintype.equivFin _

/-- The ordered star keeps each original edge label and original cusp
label. The root is indexed by `none`, and every edge starts at the
root after the unique flip of its physical sides. -/
def orderedPenaltyStar : MulticurveCutData n r where
  components := Fintype.card (branchCoordinates D c)
  genus i := D.genus (fromBranchCoordinates D c s ((branchCoordinatesFin D c).symm i))
  cuspVertex i := branchCoordinatesFin D c ((fromBranchCoordinates D c s).symm (D.cuspVertex i))
  edgeVertex e := branchCoordinatesFin D c <|
    if e.2=0 then none
    else some ((penaltyBranchVertexEquiv D c s).symm ⟨penaltyEdgeBranch D c hc e.1,penaltyEdgeBranch_ne D c hc e.1⟩)

private theorem flip_rev_eq_zero (i j : Fin 2) :
    (if decide (i≠0) then j.rev else j)=0 ↔ j=i := by
  fin_cases i <;> fin_cases j <;> decide

@[simp] private theorem fromBranchCoordinates_none : fromBranchCoordinates D c s none = c := by
  simp [fromBranchCoordinates]

@[simp] private theorem fromBranchCoordinates_some (i : PenaltyBranchIndex D c) :
    fromBranchCoordinates D c s (some i) = (penaltyBranchVertexEquiv D c s i).val := by
  simp [fromBranchCoordinates]

/-- This isomorphism preserves the labels of cusps and the physical
labels of parallel cuffs. Only the choice of each cuff's first side is
normalized. -/
def orderedPenaltyStarIsomorphism : D.Isomorphism (orderedPenaltyStar D c hc s) where
  vertexEquiv := (fromBranchCoordinates D c s).symm.trans (branchCoordinatesFin D c)
  flip e := decide (penaltyEdgeRootSide D c hc e≠0)
  genus_eq i := by
    change D.genus ((fromBranchCoordinates D c s) ((branchCoordinatesFin D c).symm
      ((branchCoordinatesFin D c) ((fromBranchCoordinates D c s).symm i)))) = D.genus i
    rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  cusp_eq _ := rfl
  edge_eq e j := by
    change (branchCoordinatesFin D c) ((fromBranchCoordinates D c s).symm (D.edgeVertex (e,j))) =
      (orderedPenaltyStar D c hc s).edgeVertex (e,if decide (penaltyEdgeRootSide D c hc e≠0) then j.rev else j)
    simp only [orderedPenaltyStar,flip_rev_eq_zero]
    apply congrArg (branchCoordinatesFin D c)
    by_cases hj : j=penaltyEdgeRootSide D c hc e
    · rw [ite_eq_left hj,hj,penaltyEdgeRootSide_mem D c hc]
      exact (Equiv.symm_apply_eq _).2 (fromBranchCoordinates_none D c s).symm
    · rw [ite_eq_right hj,opposite_of_ne _ _ hj]
      apply (fromBranchCoordinates D c s).injective
      rw [Equiv.apply_symm_apply,fromBranchCoordinates_some,Equiv.apply_symm_apply]
      rfl

/-- Distinct branch orderings give distinct fully labelled star data,
even for repeated cusp-free types. The physical cuff labels recover
the coordinate of every complementary component. -/
theorem orderedPenaltyStar_injective (hr : 1 ≤ r) (hconn : D.ConnectedWithin Finset.univ) :
    Function.Injective (orderedPenaltyStar D c hc) := by
  intro s₁ s₂ heq
  have hs : (penaltyBranchVertexEquiv D c s₁).symm = (penaltyBranchVertexEquiv D c s₂).symm := by
    apply Equiv.ext
    intro b
    obtain ⟨⟨e,j⟩,he⟩ := CutGraphData.edgeVertex_surjective D hr hconn b.val
    have hn : j ≠ penaltyEdgeRootSide D c hc e := by
      intro hj
      rw [hj,penaltyEdgeRootSide_mem D c hc] at he
      exact b.property he.symm
    have hb : (⟨penaltyEdgeBranch D c hc e,penaltyEdgeBranch_ne D c hc e⟩ :
        {v : Fin D.components // v ≠ c}) = b := by
      apply Subtype.ext
      simpa only [penaltyEdgeBranch,←opposite_of_ne _ _ hn] using he
    have hData := congrArg (fun E : MulticurveCutData n r => (E.edgeVertex (e,1)).val) heq
    have h₁ : (1 : Fin 2) ≠ 0 := by decide
    simp only [orderedPenaltyStar,h₁,ite_false,hb] at hData
    exact Option.some.inj ((branchCoordinatesFin D c).injective (Fin.ext hData))
  have hf : penaltyBranchVertexEquiv D c s₁ = penaltyBranchVertexEquiv D c s₂ :=
    congrArg Equiv.symm hs
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have h : s₁.1.symm = s₂.1.symm := by
      apply Equiv.ext
      intro i
      apply Subtype.ext
      exact congrArg (fun E => (E (Sum.inl i)).val) hf
    exact congrArg Equiv.symm h
  · have h : s₁.2.1.symm = s₂.2.1.symm := by
      apply Equiv.ext
      intro i
      apply Subtype.ext
      exact congrArg (fun E => (E (Sum.inr (Sum.inl i))).val) hf
    exact congrArg Equiv.symm h
  · have h : s₁.2.2.symm = s₂.2.2.symm := by
      apply Equiv.ext
      intro i
      apply Subtype.ext
      exact congrArg (fun E => (E (Sum.inr (Sum.inr i))).val) hf
    exact congrArg Equiv.symm h

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g : ℕ} (o : T.Orbit g n r)

private theorem ordered_penalty_star_type
    (c : Fin (T.cut o).components)
    (hc : ∀ e : Fin r, ∃! b : Fin 2, (T.cut o).edgeVertex (e,b)=c)
    (s : PenaltyComplementOrdering (T.cut o) c) :
    let E := orderedPenaltyStar (T.cut o) c hc s
    E.ConnectedWithin Finset.univ ∧
      (∑ i : Fin E.components, E.genus i)+r+1=g+E.components ∧
      (∀ i, Stable (E.genus i) (E.boundaryCount i)) := by
  let I := orderedPenaltyStarIsomorphism (T.cut o) c hc s
  let E := orderedPenaltyStar (T.cut o) c hc s
  have hEConnected : E.ConnectedWithin Finset.univ := by
    simpa [MulticurveCutData.Isomorphism.vertices] using I.connectedWithin Finset.univ (T.cut_connected o)
  have hESum : (∑ i : Fin (T.cut o).components, (T.cut o).genus i) = ∑ i : Fin E.components, E.genus i :=
    Fintype.sum_equiv I.vertexEquiv _ _ (fun i => (I.genus_eq i).symm)
  have hECard : (T.cut o).components = E.components := by
    simpa only [Fintype.card_fin] using Fintype.card_congr I.vertexEquiv
  have hEGenus : (∑ i : Fin E.components, E.genus i)+r+1=g+E.components := by
    rw [←hESum,←hECard]
    exact T.cut_euler o
  have hEStable : ∀ i, Stable (E.genus i) (E.boundaryCount i) := by
    intro i
    obtain ⟨j,rfl⟩ := I.vertexEquiv.surjective i
    rw [I.genus_eq,←I.boundaryCount_eq]
    exact T.cut_stable o j
  exact ⟨hEConnected,hEGenus,hEStable⟩

/-- The finite orientation quotient gives unit weight to each actual
ordered star. The test may be the actual WP volume product of this
presentation. -/
theorem actual_ordered_penalty_star_signed_normalization
    (c : Fin (T.cut o).components)
    (hc : ∀ e : Fin r, ∃! b : Fin 2, (T.cut o).edgeVertex (e,b)=c)
    (s : PenaltyComplementOrdering (T.cut o) c) (value : ℝ) :
    let E := orderedPenaltyStar (T.cut o) c hc s
    let _ : ∀ a : T.Orbit g n r, Fintype ((T.cut a).Isomorphism E) :=
      fun a => isomorphismFintype (T.cut a) E
    (∑ a : T.Orbit g n r, (T.coefficient a).toReal * (∑ _ : (T.cut a).Isomorphism E, value)) = value := by
  dsimp only
  obtain ⟨hConn,hEuler,hStable⟩ := ordered_penalty_star_type T o c hc s
  exact connected_class_matching_signed_normalization T _ hConn g hEuler hStable value

/-- The orientation quotient also applies directly to the nonnegative
Mirzakhani length integrals. -/
theorem actual_ordered_penalty_star_NN_normalization
    (c : Fin (T.cut o).components)
    (hc : ∀ e : Fin r, ∃! b : Fin 2, (T.cut o).edgeVertex (e,b)=c)
    (s : PenaltyComplementOrdering (T.cut o) c) (value : ℝ≥0∞) :
    let E := orderedPenaltyStar (T.cut o) c hc s
    let _ : ∀ a : T.Orbit g n r, Fintype ((T.cut a).Isomorphism E) :=
      fun a => isomorphismFintype (T.cut a) E
    (∑ a : T.Orbit g n r, T.coefficient a * (∑ _ : (T.cut a).Isomorphism E, value)) = value := by
  dsimp only
  obtain ⟨hConn,hEuler,hStable⟩ := ordered_penalty_star_type T o c hc s
  exact connected_class_matching_NN_normalization T _ hConn g hEuler hStable value

end WP.V5.DenseGeometry
