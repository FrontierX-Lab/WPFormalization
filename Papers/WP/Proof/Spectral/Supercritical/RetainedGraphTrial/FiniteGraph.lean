import Papers.WP.Proof.Spectral.Supercritical.RetainedGraphTrial.FiniteCopy
import Papers.WP.Proof.Spectral.Supercritical.NativeRetainedStar.Selection
import Papers.WP.Proof.RandomGeometry.PlanarCutTreeOrientation

noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical
namespace WP.V5.Stage1.RetainedGraphTrial
open WP.External WP.RandomGeometry WP.V5.Stage1.NativeRetainedStar

/-- A genuine isolated singleton with no internal edge has no other
incident edge. This is a statement about the ORIGINAL cut graph. -/
theorem isolated_leaf_no_other_incidence {n r : ℕ} (D : MulticurveCutData n r)
    (side : Fin r→Finset (Fin D.components)) (e : Fin r)
    (hside : D.IsSide e (side e)) (hiso : side e={PlanarCut.childEnd D side e})
    (hint : D.internalEdges (side e)=∅) (f : Fin r) (hne : f≠e) (t : Fin 2) :
    D.edgeVertex (f,t)≠PlanarCut.childEnd D side e := by
  intro heq
  have hc := hside.2.2.1
  fin_cases t
  · have h0 : D.edgeVertex (f,0)∈side e:=by rw [hiso];simpa using heq
    by_cases h1 : D.edgeVertex (f,1)∈side e
    · have hi : f∈D.internalEdges (side e):=by simp only [MulticurveCutData.internalEdges,Finset.mem_filter,Finset.mem_univ,true_and];exact ⟨h0,h1⟩
      simp only [hint,Finset.notMem_empty] at hi
    · have hi : f∈D.crossingEdges (side e):=by simp only [MulticurveCutData.crossingEdges,Finset.mem_filter,Finset.mem_univ,true_and];exact Or.inl ⟨h0,h1⟩
      rw [hc,Finset.mem_singleton] at hi
      exact hne hi
  · have h1 : D.edgeVertex (f,1)∈side e:=by rw [hiso];simpa using heq
    by_cases h0 : D.edgeVertex (f,0)∈side e
    · have hi : f∈D.internalEdges (side e):=by simp only [MulticurveCutData.internalEdges,Finset.mem_filter,Finset.mem_univ,true_and];exact ⟨h0,h1⟩
      simp only [hint,Finset.notMem_empty] at hi
    · have hi : f∈D.crossingEdges (side e):=by simp only [MulticurveCutData.crossingEdges,Finset.mem_filter,Finset.mem_univ,true_and];exact Or.inr ⟨h1,h0⟩
      rw [hc,Finset.mem_singleton] at hi
      exact hne hi

/-- Copying root values on every unselected original component kills
ALL discarded edge energies and keeps exactly the original full conductances. -/
theorem retainedCopy_graph_energy {n r : ℕ} (D : MulticurveCutData n r)
    (side : Fin r→Finset (Fin D.components)) (hside : ∀e,D.IsSide e (side e))
    (E : Finset (Fin r)) (root : Fin D.components)
    (hiso : ∀e∈E,side e={PlanarCut.childEnd D side e})
    (hparent : ∀e∈E,PlanarCut.parentEnd D side e=root)
    (hint : ∀e∈E,D.internalEdges (side e)=∅)
    (hinj : Function.Injective (fun j : Fin E.card=>PlanarCut.childEnd D side (selectedEdge E j)))
    (hroot : ∀j : Fin E.card,PlanarCut.childEnd D side (selectedEdge E j)≠root)
    (kap : Fin r→ℝ) (a : Option (Fin E.card)→ℂ) :
    let leaf:=fun j : Fin E.card=>PlanarCut.childEnd D side (selectedEdge E j)
    (∑e,kap e*‖retainedCopy leaf a (D.edgeVertex (e,0))-
      retainedCopy leaf a (D.edgeVertex (e,1))‖^2)=
        ∑j,kap (selectedEdge E j)*‖a (some j)-a none‖^2 := by
  classical
  dsimp only
  let leaf:=fun j : Fin E.card=>PlanarCut.childEnd D side (selectedEdge E j)
  have heMem (j : Fin E.card) : selectedEdge E j∈E:= selectedEdge_mem E j
  have hsum : (∑e,kap e*‖retainedCopy leaf a (D.edgeVertex (e,0))-
      retainedCopy leaf a (D.edgeVertex (e,1))‖^2)=
      ∑e∈E,kap e*‖retainedCopy leaf a (D.edgeVertex (e,0))-
        retainedCopy leaf a (D.edgeVertex (e,1))‖^2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ E)
    intro f _ hf
    have hnone (t : Fin 2) : ∀j : Fin E.card,leaf j≠D.edgeVertex (f,t):=by
      intro j hj
      exact isolated_leaf_no_other_incidence D side (selectedEdge E j) (hside _)
        (hiso _ (heMem j)) (hint _ (heMem j)) f (fun he=>hf (he ▸ heMem j)) t hj.symm
    rw [retainedCopy_unselected leaf a _ (hnone 0),retainedCopy_unselected leaf a _ (hnone 1)]
    simp only [sub_self,norm_zero,zero_pow (by omega : 2≠0),mul_zero]
  rw [hsum,←selectedEdge_sum E]
  apply Finset.sum_congr rfl
  intro j _
  have hleaf := retainedCopy_leaf leaf hinj a j
  have hpar : retainedCopy leaf a (PlanarCut.parentEnd D side (selectedEdge E j))=a none:=by
    rw [hparent _ (heMem j)]
    exact retainedCopy_unselected leaf a root hroot
  rcases PlanarCut.parent_child_endpoints D side (selectedEdge E j) with h|h
  · rw [h.1,h.2,hpar,hleaf,norm_sub_rev]
  · rw [h.1,h.2,hpar,hleaf]

end WP.V5.Stage1.RetainedGraphTrial
