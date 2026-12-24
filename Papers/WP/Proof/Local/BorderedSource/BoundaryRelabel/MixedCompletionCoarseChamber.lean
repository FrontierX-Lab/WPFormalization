import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MixedChamberCofiniteCompletion

/-! Cutting the added waists separates just the auxiliary pants.
Every original chamber lies in one common retained component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function WP.External

namespace WP.V5.BoundaryRelabelProposal

variable {a k r : ℕ} (D : MulticurveCutData (a+k) r)
local notation "C" => mixedChamberCofiniteCompletion D
local notation "old" => Fin.castAdd k
local notation "added" => Fin.natAdd D.components

/-- The retained seams in the coarse completion cut are the newly
attached waists, in the original positive-label order. -/
def mixedCompletionKeepWaists (r k : ℕ) : Fin k ↪ Fin (r+k) where
  toFun := Fin.natAdd r
  inj' i j he := by
    have hv := congrArg Fin.val he
    simp only [Fin.val_natAdd] at hv
    exact Fin.ext (by omega)

private theorem completion_old_edge_omitted (i : Fin r) :
    (old i : Fin (r+k)) ∉ range (mixedCompletionKeepWaists r k) := by
  rintro ⟨j,h⟩
  change Fin.natAdd r j = old i at h
  have hv := congrArg Fin.val h
  simp only [Fin.val_natAdd,Fin.val_castAdd] at hv
  omega

private theorem completion_omitted_eq_old (i : Fin (r+k))
    (hi : i ∉ range (mixedCompletionKeepWaists r k)) :
    ∃ j : Fin r, old j = i := by
  revert hi
  refine Fin.addCases ?_ ?_ i
  · exact fun j _ => ⟨j,rfl⟩
  · exact fun j hj => (hj ⟨j,rfl⟩).elim

/-- This is the actual omitted-seam relation used by the original
coarse finite-cut chamber classification. -/
def mixedCompletionOmittedStep (v w : Fin (C).components) : Prop :=
  ∃ i : Fin (r+k), i ∉ range (mixedCompletionKeepWaists r k) ∧
    ∃ e e' : Fin 2, (C).edgeVertex (i,e) = v ∧ (C).edgeVertex (i,e') = w

private theorem mixedCompletionOmittedStep_endpoints {v w : Fin (C).components}
    (h : mixedCompletionOmittedStep D v w) :
    v ∈ range (old : Fin D.components → _) ∧ w ∈ range (old : Fin D.components → _) := by
  obtain ⟨i,hi,e,e',hv,hw⟩ := h
  obtain ⟨j,rfl⟩ := completion_omitted_eq_old i hi
  exact ⟨⟨D.edgeVertex (j,e),(completion_edge_original D j e).symm.trans hv⟩,
    ⟨D.edgeVertex (j,e'),(completion_edge_original D j e').symm.trans hw⟩⟩

/-- The actual zero-pattern completion has exactly one coarse vertex
assembled from all original connected children. -/
theorem mixed_completion_original_coarse_component (hD : D.ConnectedWithin Finset.univ)
    (c : Fin D.components) (v : Fin (C).components) :
    Relation.ReflTransGen (mixedCompletionOmittedStep D) (old c) v ↔
      v ∈ range (old : Fin D.components → _) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨c,rfl⟩
    | tail _ he _ => exact (mixedCompletionOmittedStep_endpoints D he).2
  · rintro ⟨w,rfl⟩
    have hPath := hD.2 c (Finset.mem_univ c) w (Finset.mem_univ w)
    induction hPath with
    | refl => exact .refl
    | tail _ he ih =>
      obtain ⟨_,_,i,hi | hi⟩ := he
      · exact .tail ih ⟨old i,completion_old_edge_omitted i,0,1,
          (completion_edge_original D i 0).trans (congrArg old hi.1),
          (completion_edge_original D i 1).trans (congrArg old hi.2)⟩
      · exact .tail ih ⟨old i,completion_old_edge_omitted i,1,0,
          (completion_edge_original D i 1).trans (congrArg old hi.1),
          (completion_edge_original D i 0).trans (congrArg old hi.2)⟩

/-- Each auxiliary two-cusp pants is its own coarse component. -/
theorem mixed_completion_added_coarse_component (i : Fin k) (v : Fin (C).components) :
    Relation.ReflTransGen (mixedCompletionOmittedStep D) (added i) v ↔ v = added i := by
  have hOutside : added i ∉ range (old : Fin D.components → _) := by
    rintro ⟨c,he⟩
    have hv := congrArg Fin.val he
    simp only [Fin.val_natAdd,Fin.val_castAdd] at hv
    omega
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ he ih =>
      exact (hOutside (ih ▸ (mixedCompletionOmittedStep_endpoints D he).1)).elim
  · rintro rfl
    exact .refl

theorem mixed_completion_euler_same_genus {g : ℕ}
    (h : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components) :
    (∑ c : Fin (C).components, (C).genus c) + (r+k) + 1 = g + (C).components := by
  change (∑ c : Fin (D.components+k), Fin.addCases D.genus (fun _ => 0) c) +
    (r+k) + 1 = g + (D.components+k)
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right,Finset.sum_const_zero,add_zero]
  omega

#print axioms mixed_completion_original_coarse_component
#print axioms mixed_completion_added_coarse_component
#print axioms mixed_completion_euler_same_genus

end WP.V5.BoundaryRelabelProposal
