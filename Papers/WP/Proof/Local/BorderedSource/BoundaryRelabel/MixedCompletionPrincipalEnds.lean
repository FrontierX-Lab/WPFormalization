import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MixedCompletionNativeCoarsening

/-! The principal component of the actual mixed completion retains
exactly the original cusp marks and the prescribed positive waists. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open Set Function WP.External
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

variable {a k r : ℕ} (D : MulticurveCutData (a+k) r)
variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (κ : Fin (r+k) → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
    (Ico 0 (Classes.length Δ (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin (a+(k+k)) ≃ ParabolicCuspClass Δ)
local notation "C" => mixedChamberCofiniteCompletion D
local notation "M" => cutData Δ κ hi hs hd hf β
local notation "I" => mixedCompletionKeepWaists r k
local notation "P" => cutData Δ (κ ∘ I) (hi.comp (I).injective) (fun i => hs (I i))
  (fun i j h => hd (I i) (I j) ((I).injective.ne h)) hf β
local notation "parent" => nativeOrderedParentLabel Δ κ hi hs hd hf β I
local notation "old" => Fin.castAdd k
local notation "added" => Fin.natAdd D.components


private theorem completion_added_outside_original_vertices (i : Fin k) :
    (added i) ∉ range (old : Fin D.components → _) := by
  rintro ⟨c,h⟩
  have hv := congrArg Fin.val h
  simp only [Fin.val_natAdd,Fin.val_castAdd] at hv
  omega

private theorem completion_retained_cusp_idx (i : Fin (a+(k+k))) :
    (C).cuspVertex i ∈ range (old : Fin D.components → _) ↔
      i ∈ range (Fin.castAdd (k+k) : Fin a → _) := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [completion_cusp_original]
    exact ⟨fun _ => ⟨j,rfl⟩,fun _ => ⟨D.cuspVertex (Fin.castAdd k j),rfl⟩⟩
  · intro j
    have hj : Fin.natAdd a j ∉ range (Fin.castAdd (k+k) : Fin a → _) := by
      rintro ⟨v,h⟩
      have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd,Fin.val_castAdd] at hv
      omega
    apply iff_of_false _ hj
    revert hj
    refine Fin.addCases ?_ ?_ j
    · intro u _
      rw [completion_cusp_left]
      exact completion_added_outside_original_vertices D u
    · intro u _
      rw [completion_cusp_right]
      exact completion_added_outside_original_vertices D u

/-- The exact ambient cusp labels of the principal mixed component are
the original zero-length labels, with neither new cusp of any cap. -/
theorem native_mixed_completion_principal_cusp_labels
    (hD : D.ConnectedWithin Finset.univ) (E : (C).Isomorphism M) (root : Fin D.components) (i : Fin (a+(k+k))) :
    (P).cuspVertex i = parent (E.vertexEquiv (old root)) ↔ i ∈ range (Fin.castAdd (k+k) : Fin a → _) := by
  have hMark := (nativeOrderedCutGluing Δ κ hi hs hd hf β I).cusp_eq i
  change (P).cuspVertex i = parent ((M).cuspVertex i) at hMark
  rw [hMark,← E.cusp_eq,eq_comm]
  exact ((native_mixed_completion_coarse_chambers D Δ κ hi hs hd hf β hD E).1
    root ((C).cuspVertex i)).trans (completion_retained_cusp_idx D i)

/-- Each retained waist has precisely one original half-side on the
principal mixed component. The input permutation records its literal
native orientation on the actual coarse cut. -/
theorem native_mixed_completion_principal_waist_side
    (hD : D.ConnectedWithin Finset.univ) (E : (C).Isomorphism M) (root : Fin D.components) (i : Fin k) (j : Fin 2) :
    (P).edgeVertex (i,if E.flip (I i) then j.rev else j) = parent (E.vertexEquiv (old root)) ↔ j = 0 := by
  let s := if E.flip (I i) then j.rev else j
  have hSide := (nativeOrderedCutGluing Δ κ hi hs hd hf β I).edge_eq i s
  change (P).edgeVertex (i,s) = parent ((M).edgeVertex (I i,s)) at hSide
  have hFine := E.edge_eq (I i) j
  change E.vertexEquiv ((C).edgeVertex (I i,j)) = (M).edgeVertex (I i,s) at hFine
  change (P).edgeVertex (i,s) = parent (E.vertexEquiv (old root)) ↔ _
  rw [hSide,← hFine,eq_comm]
  refine ((native_mixed_completion_coarse_chambers D Δ κ hi hs hd hf β hD E).1
    root ((C).edgeVertex (I i,j))).trans ?_
  change (C).edgeVertex (Fin.natAdd r i,j) ∈ range (old : Fin D.components → _) ↔ j = 0
  refine Fin.cases ?_ (fun t => ?_) j
  · rw [completion_edge_left]
    exact ⟨fun _ => rfl,fun _ => ⟨D.cuspVertex (Fin.natAdd a i),rfl⟩⟩
  · have ht : t = 0 := Subsingleton.elim _ _
    subst t
    change (C).edgeVertex (Fin.natAdd r i,1) ∈ range (old : Fin D.components → _) ↔
      (1 : Fin 2) = 0
    rw [completion_edge_right]
    exact iff_of_false (completion_added_outside_original_vertices D i) (by decide)

#print axioms native_mixed_completion_principal_cusp_labels
#print axioms native_mixed_completion_principal_waist_side

end WP.V5.BoundaryRelabelProposal
