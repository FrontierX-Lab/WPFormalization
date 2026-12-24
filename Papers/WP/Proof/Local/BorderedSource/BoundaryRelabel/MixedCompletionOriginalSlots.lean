import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MixedChamberCofiniteCompletion

/-! The original pieces in the cofinite completion keep precisely their
peripheral slots and physical lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Set Function

namespace WP.V5.BoundaryRelabelProposal

open WP.External
variable {a k r : ℕ} (D : MulticurveCutData (a+k) r)
local notation "C" => mixedChamberCofiniteCompletion D
local notation "old" => Fin.castAdd k
local notation "added" => Fin.natAdd D.components

private theorem old_vertex_ne_completed_pants (c : Fin D.components) (i : Fin k) :
    old c ≠ added i := by
  intro he
  have h := congrArg Fin.val he
  simp only [Fin.val_castAdd,Fin.val_natAdd] at h
  omega

variable (c : Fin D.components)

private def mapOriginalBoundaryCusp (i : Fin (a+k)) :
    D.cuspVertex i = c → (C).Boundary (old c) :=
  Fin.addCases
    (fun j hj => .inl ⟨Fin.castAdd (k+k) j,
      (completion_cusp_original D j).trans (congrArg old hj)⟩)
    (fun j hj => .inr ⟨(Fin.natAdd r j,0),
      (completion_edge_left D j).trans (congrArg old hj)⟩) i

private def mapOriginalBoundary : D.Boundary c → (C).Boundary (old c)
  | .inl ⟨i,hi⟩ => mapOriginalBoundaryCusp D c i hi
  | .inr ⟨(i,s),hi⟩ => .inr ⟨(Fin.castAdd k i,s),
      (completion_edge_original D i s).trans (congrArg old hi)⟩

private def originalBoundaryCuspOfCompleted (i : Fin (a+(k+k))) :
    (C).cuspVertex i = old c → D.Boundary c :=
  Fin.addCases
    (fun j hj => .inl ⟨Fin.castAdd k j,Fin.castAdd_inj.mp ((completion_cusp_original D j).symm.trans hj)⟩)
    (Fin.addCases
      (fun j hj => (old_vertex_ne_completed_pants D c j (hj.symm.trans (completion_cusp_left D j))).elim)
      (fun j hj => (old_vertex_ne_completed_pants D c j (hj.symm.trans (completion_cusp_right D j))).elim))
    i

private def originalBoundaryEdgeOfCompleted (i : Fin (r+k)) (s : Fin 2) :
    (C).edgeVertex (i,s) = old c → D.Boundary c :=
  Fin.addCases
    (fun j hj => .inr ⟨(j,s), Fin.castAdd_inj.mp ((completion_edge_original D j s).symm.trans hj)⟩)
    (fun j hj => by
      revert hj
      refine Fin.cases ?_ (fun u hu => ?_) s
      · intro hz
        exact .inl ⟨Fin.natAdd a j, Fin.castAdd_inj.mp ((completion_edge_left D j).symm.trans hz)⟩
      · have he : u = 0 := Subsingleton.elim _ _
        subst u
        exact (old_vertex_ne_completed_pants D c j (hu.symm.trans (completion_edge_right D j))).elim)
    i

private def originalBoundaryOfCompleted : (C).Boundary (old c) → D.Boundary c
  | .inl ⟨i,hi⟩ => originalBoundaryCuspOfCompleted D c i hi
  | .inr ⟨(i,s),hi⟩ => originalBoundaryEdgeOfCompleted D c i s hi

/-- An original cusp slot stays a cusp if its length is zero, and
otherwise becomes the original-side incidence of its own new seam. -/
def originalBoundaryCompletionEquiv : D.Boundary c ≃ (C).Boundary (old c) where
  toFun := mapOriginalBoundary D c
  invFun := originalBoundaryOfCompleted D c
  left_inv := by
    rintro (⟨i,hi⟩ | ⟨⟨i,s⟩,hi⟩)
    · revert hi
      refine Fin.addCases ?_ ?_ i
      · intro j hj
        simp only [mapOriginalBoundary,mapOriginalBoundaryCusp,Fin.addCases_left,
          originalBoundaryOfCompleted,originalBoundaryCuspOfCompleted]
      · intro j hj
        simp only [mapOriginalBoundary,mapOriginalBoundaryCusp,Fin.addCases_right,
          originalBoundaryOfCompleted,originalBoundaryEdgeOfCompleted,Fin.cases_zero]
    · simp only [mapOriginalBoundary,originalBoundaryOfCompleted,
        originalBoundaryEdgeOfCompleted,Fin.addCases_left]
  right_inv := by
    rintro (⟨i,hi⟩ | ⟨⟨i,s⟩,hi⟩)
    · revert hi
      refine Fin.addCases ?_ ?_ i
      · intro j hj
        simp only [originalBoundaryOfCompleted,originalBoundaryCuspOfCompleted,
          Fin.addCases_left,mapOriginalBoundary,mapOriginalBoundaryCusp]
      · intro j hj
        revert hj
        refine Fin.addCases ?_ ?_ j
        · intro j hj
          exact (old_vertex_ne_completed_pants D c j (hj.symm.trans (completion_cusp_left D j))).elim
        · intro j hj
          exact (old_vertex_ne_completed_pants D c j (hj.symm.trans (completion_cusp_right D j))).elim
    · revert hi
      refine Fin.addCases ?_ ?_ i
      · intro j hj
        simp only [mapOriginalBoundary,originalBoundaryOfCompleted,
          originalBoundaryEdgeOfCompleted,Fin.addCases_left]
      · intro j
        refine Fin.cases ?_ (fun u hu => ?_) s
        · intro hj
          simp only [originalBoundaryOfCompleted,originalBoundaryEdgeOfCompleted,Fin.addCases_right,
            Fin.cases_zero,mapOriginalBoundary,mapOriginalBoundaryCusp]
        · have he : u = 0 := Subsingleton.elim _ _
          subst u
          exact (old_vertex_ne_completed_pants D c j (hu.symm.trans (completion_edge_right D j))).elim

theorem completion_original_boundaryCount :
    (C).boundaryCount (old c) = D.boundaryCount c :=
  (Fintype.card_congr (originalBoundaryCompletionEquiv D c)).symm

/-- The original order of the mixed external vector has its actual
zero labels followed by the positive external lengths. -/
def originalMixedBoundaryLength (x : Fin r → ℝ) (L : Fin k → ℝ) : D.Boundary c → ℝ
  | .inl i => Fin.append (fun _ : Fin a => 0) L i.val
  | .inr i => x i.val.1

/-- Original peripheral lengths and all original seam periods coincide
with the indexed physical lengths read by the cofinite sewing theorem. -/
theorem completion_original_boundaryLength (x : Fin r → ℝ) (L : Fin k → ℝ) (b : D.Boundary c) :
    (C).boundaryLengths (mixedChamberCompletionEdgeLengths x L) (old c)
      ((Fintype.equivFin ((C).Boundary (old c))) (originalBoundaryCompletionEquiv D c b)) =
        originalMixedBoundaryLength D c x L b := by
  unfold MulticurveCutData.boundaryLengths
  rw [Equiv.symm_apply_apply]
  rcases b with ⟨i,hi⟩ | ⟨⟨i,s⟩,hi⟩
  · revert hi
    refine Fin.addCases ?_ ?_ i
    · intro j hj
      simp only [originalBoundaryCompletionEquiv,Equiv.coe_fn_mk,mapOriginalBoundary,
        mapOriginalBoundaryCusp,Fin.addCases_left,originalMixedBoundaryLength,Fin.append_left]
    · intro j hj
      simp only [originalBoundaryCompletionEquiv,Equiv.coe_fn_mk,mapOriginalBoundary,
        mapOriginalBoundaryCusp,Fin.addCases_right,originalMixedBoundaryLength,
        mixedChamberCompletionEdgeLengths,Fin.append_right]
  · simp only [originalBoundaryCompletionEquiv,Equiv.coe_fn_mk,mapOriginalBoundary,
      originalMixedBoundaryLength,mixedChamberCompletionEdgeLengths,Fin.append_left]

#print axioms originalBoundaryCompletionEquiv
#print axioms completion_original_boundaryCount
#print axioms completion_original_boundaryLength

end WP.V5.BoundaryRelabelProposal
