import Papers.WP.Proof.Geometry.ActualCuspCutoff.TriangleAssembly

/-! Use the exact one-skeleton of the selected triangles in both the
geometric graph ball and in the resistance energy. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped Classical

namespace WP.V5.Spectral.PlanarCutoffs

variable {I V : Type*}

/-- The one-skeleton has precisely the two distinct vertices of a
common triangle as its possible edges. -/
def triangleOneSkeleton (verts : I → Fin 3 → V) : SimpleGraph V where
  Adj v w := v ≠ w ∧ ∃ i a b, verts i a = v ∧ verts i b = w
  symm := ⟨by
    rintro v w ⟨h, i, a, b, ha, hb⟩
    exact ⟨h.symm,i,b,a,hb,ha⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem triangle_one_skeleton_adj (verts : I → Fin 3 → V)
    (hInjective : ∀ i, Function.Injective (verts i)) (i : I) (a b : Fin 3) (h : a ≠ b) :
    (triangleOneSkeleton verts).Adj (verts i a) (verts i b) :=
  ⟨fun he => h (hInjective i he),i,a,b,rfl,rfl⟩

theorem triangle_edge_in_one_skeleton [Fintype V] (verts : I → Fin 3 → V)
    (hInjective : ∀ i, Function.Injective (verts i)) (i : I) (j : Fin 3) :
    triangleEdges (verts i) j ∈ (triangleOneSkeleton verts).edgeFinset := by
  apply SimpleGraph.mem_edgeFinset.mpr
  fin_cases j
  · exact (SimpleGraph.mem_edgeSet _).mpr
      (triangle_one_skeleton_adj verts hInjective i 0 1 (by decide))
  · exact (SimpleGraph.mem_edgeSet _).mpr
      (triangle_one_skeleton_adj verts hInjective i 1 2 (by decide))
  · exact (SimpleGraph.mem_edgeSet _).mpr
      (triangle_one_skeleton_adj verts hInjective i 2 0 (by decide))

private theorem triangle_edges_injective (v : Fin 3 → V) (hv : Function.Injective v) :
    Function.Injective (triangleEdges v) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [triangleEdges,hv.eq_iff] at h ⊢

/-- An edge with at most two incident closed faces gives at most two
occurrences in the actual energy sum. A triangle with distinct vertices
contributes any one edge only once. -/
theorem triangle_edge_occurrences_le_faces [Fintype I] (verts : I → Fin 3 → V)
    (hInjective : ∀ i, Function.Injective (verts i)) (e : Sym2 V) :
    ((Finset.univ : Finset (I × Fin 3)).filter
      (fun ij => triangleEdges (verts ij.1) ij.2 = e)).card ≤
      ((Finset.univ : Finset I).filter (fun i => e ∈ range (triangleEdges (verts i)))).card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro ij hij
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ij.2,(Finset.mem_filter.mp hij).2⟩
  · rintro ⟨i,a⟩ hi ⟨j,b⟩ hj he
    change i = j at he
    subst j
    have hb : a = b := triangle_edges_injective (verts i) (hInjective i)
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    rw [hb]

end WP.V5.Spectral.PlanarCutoffs
