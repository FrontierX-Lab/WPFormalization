import Papers.WP.Proof.External.MulticurveCutData

/-! Complete a mixed sewing graph by pairing each positive external
cuff with the geodesic cuff of a genuine two-cusp pants piece. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

open Set Function

namespace WP.V5.BoundaryRelabelProposal

open WP.External

variable {a k r : ℕ} (D : MulticurveCutData (a+k) r)

private def completionCuspVertex : Fin (a+(k+k)) → Fin (D.components+k) :=
  Fin.addCases (fun i => Fin.castAdd k (D.cuspVertex (Fin.castAdd k i)))
    (Fin.addCases (Fin.natAdd D.components) (Fin.natAdd D.components))

private def completionEdgeVertex : Fin (r+k) × Fin 2 → Fin (D.components+k) :=
  fun p => Fin.addCases (fun i => Fin.castAdd k (D.edgeVertex (i,p.2)))
    (fun i => Fin.cases (Fin.castAdd k (D.cuspVertex (Fin.natAdd a i)))
      (fun _ => Fin.natAdd D.components i) p.2) p.1

/-- Keep all genuine interior seams. Each positive original external
label becomes one new seam and one attached two-cusp pants vertex. -/
def mixedChamberCofiniteCompletion : MulticurveCutData (a+(k+k)) (r+k) where
  components := D.components + k
  genus := Fin.addCases D.genus (fun _ => 0)
  cuspVertex := completionCuspVertex D
  edgeVertex := completionEdgeVertex D

local notation "C" => mixedChamberCofiniteCompletion D
local notation "old" => Fin.castAdd k
local notation "added" => Fin.natAdd D.components

@[simp] theorem completion_cusp_original (i : Fin a) :
    (C).cuspVertex (Fin.castAdd (k+k) i) = old (D.cuspVertex (Fin.castAdd k i)) := by
  simp only [mixedChamberCofiniteCompletion,completionCuspVertex,Fin.addCases_left]

@[simp] theorem completion_cusp_left (i : Fin k) :
    (C).cuspVertex (Fin.natAdd a (Fin.castAdd k i)) = added i := by
  simp only [mixedChamberCofiniteCompletion,completionCuspVertex,Fin.addCases_left,Fin.addCases_right]

@[simp] theorem completion_cusp_right (i : Fin k) :
    (C).cuspVertex (Fin.natAdd a (Fin.natAdd k i)) = added i := by
  simp only [mixedChamberCofiniteCompletion,completionCuspVertex,Fin.addCases_right]

@[simp] theorem completion_edge_original (i : Fin r) (j : Fin 2) :
    (C).edgeVertex (Fin.castAdd k i,j) = old (D.edgeVertex (i,j)) := by
  simp [mixedChamberCofiniteCompletion,completionEdgeVertex]

@[simp] theorem completion_edge_left (i : Fin k) :
    (C).edgeVertex (Fin.natAdd r i,0) = old (D.cuspVertex (Fin.natAdd a i)) := by
  simp [mixedChamberCofiniteCompletion,completionEdgeVertex]

@[simp] theorem completion_edge_right (i : Fin k) :
    (C).edgeVertex (Fin.natAdd r i,1) = added i := by
  simp only [mixedChamberCofiniteCompletion,completionEdgeVertex,Fin.addCases_right]
  have hOne : (1 : Fin 2) = (0 : Fin 1).succ := rfl
  rw [hOne,Fin.cases_succ]

private theorem completion_old_path (c d : Fin D.components)
    (hD : D.ConnectedWithin Finset.univ) :
    Relation.ReflTransGen ((C).AdjacentWithin Finset.univ) (old c) (old d) := by
  have hp := hD.2 c (Finset.mem_univ c) d (Finset.mem_univ d)
  induction hp with
  | refl => exact .refl
  | tail _ hStep ih =>
    refine .tail ih ?_
    obtain ⟨_,_,i,he | he⟩ := hStep
    · exact ⟨Finset.mem_univ _,Finset.mem_univ _,Fin.castAdd k i,
        Or.inl ⟨by simpa only [completion_edge_original] using congrArg old he.1,
          by simpa only [completion_edge_original] using congrArg old he.2⟩⟩
    · exact ⟨Finset.mem_univ _,Finset.mem_univ _,Fin.castAdd k i,
        Or.inr ⟨by simpa only [completion_edge_original] using congrArg old he.1,
          by simpa only [completion_edge_original] using congrArg old he.2⟩⟩

/-- The genuine completed sewing graph is connected, with each new
pants attached only at its prescribed positive original cuff. -/
theorem mixed_chamber_cofinite_completion_connected (hD : D.ConnectedWithin Finset.univ) :
    (C).ConnectedWithin Finset.univ := by
  obtain ⟨c,_⟩ := hD.1
  refine ⟨⟨old c,Finset.mem_univ _⟩,fun v _ w _ => ?_⟩
  have hUp (v : Fin (D.components+k)) :
      Relation.ReflTransGen ((C).AdjacentWithin Finset.univ) (old c) v := by
    refine Fin.addCases (fun d => completion_old_path D c d hD) (fun i => ?_) v
    let d := D.cuspVertex (Fin.natAdd a i)
    refine .tail (completion_old_path D c d hD) ⟨Finset.mem_univ _,Finset.mem_univ _,Fin.natAdd r i,?_⟩
    exact Or.inl ⟨completion_edge_left D i,completion_edge_right D i⟩
  have hDown (v : Fin (D.components+k)) :
      Relation.ReflTransGen ((C).AdjacentWithin Finset.univ) v (old c) := by
    refine Fin.addCases (fun d => completion_old_path D d c hD) (fun i => ?_) v
    let d := D.cuspVertex (Fin.natAdd a i)
    have hStep : (C).AdjacentWithin Finset.univ (added i) (old d) :=
      ⟨Finset.mem_univ _,Finset.mem_univ _,Fin.natAdd r i,
        Or.inr ⟨completion_edge_right D i,completion_edge_left D i⟩⟩
    exact (Relation.ReflTransGen.single hStep).trans (completion_old_path D d c hD)
  exact (hDown v).trans (hUp w)

/-- Original seams keep their periods and each new seam takes the
positive external length of the original label it completes. -/
def mixedChamberCompletionEdgeLengths (x : Fin r → ℝ) (L : Fin k → ℝ) : Fin (r+k) → ℝ :=
  Fin.append x L

theorem mixedChamberCompletionEdgeLengths_pos (x : Fin r → ℝ) (L : Fin k → ℝ)
    (hx : ∀ i, 0 < x i) (hL : ∀ i, 0 < L i) :
    ∀ j, 0 < mixedChamberCompletionEdgeLengths x L j := by
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simpa only [mixedChamberCompletionEdgeLengths,Fin.append_left] using hx i
  · intro i
    simpa only [mixedChamberCompletionEdgeLengths,Fin.append_right] using hL i

#print axioms mixed_chamber_cofinite_completion_connected
#print axioms mixedChamberCompletionEdgeLengths_pos

end WP.V5.BoundaryRelabelProposal
