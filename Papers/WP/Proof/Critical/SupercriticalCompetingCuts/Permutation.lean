import Papers.WP.Proof.Critical.CutRestrictionCombinatorics
import Papers.WP.Proof.Critical.CutRealizationTransport

noncomputable section
set_option autoImplicit false
open Set
open scoped Classical BigOperators
namespace WP.V5.CompetingCuts
open WP.External WP.Critical

/-- Forgetting no curve glues no edge. The original complete component map
is therefore a bijection; this is derived from the existing cut functoriality. -/
lemma full_reindex_vertices_bijective {n r : ℕ} {D E : MulticurveCutData n r}
    (e : Equiv.Perm (Fin r)) (R : D.Gluing e.toEmbedding E) :
    Function.Bijective R.vertexMap := by
  refine ⟨?_,R.vertex_surjective⟩
  intro a b hab
  have hp := R.fiber_connected a b hab
  induction hp with
  | refl => rfl
  | @tail b c _h hbc _ih =>
    obtain ⟨j,hj,_hinc⟩ := hbc
    exact False.elim (hj (e.surjective j))

/-- The original genus labels are unchanged by a full reordering. -/
lemma full_reindex_genus {n r : ℕ} {D E : MulticurveCutData n r}
    (e : Equiv.Perm (Fin r)) (R : D.Gluing e.toEmbedding E) (a : Fin D.components) :
    E.genus (R.vertexMap a)=D.genus a := by
  have hi := (full_reindex_vertices_bijective e R).1
  have hf : Finset.univ.filter (fun b => R.vertexMap b=R.vertexMap a)={a} := by
    ext b
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact hi.eq_iff
  have hd : Finset.univ.filter (fun j : Fin r => j ∉ Set.range e.toEmbedding ∧
      R.vertexMap (D.edgeVertex (j,0))=R.vertexMap a)=∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro j _hj h
    exact h.1 (e.surjective j)
  have he := R.genus_euler (R.vertexMap a)
  rw [hf,hd,Finset.card_singleton,Finset.card_empty,Finset.sum_singleton] at he
  omega

/-- A genuine two-side boundary cut has no loop at either side. This is
stronger than merely having two vertices; redundant internal cuts are not
silently identified with a common two-sided boundary. -/
def TwoSide {n r : ℕ} (D : MulticurveCutData n r) : Prop :=
  D.components=2 ∧ ∀ e : Fin r, D.edgeVertex (e,0)≠D.edgeVertex (e,1)

lemma full_reindex_twoSide {n r : ℕ} {D E : MulticurveCutData n r}
    (e : Equiv.Perm (Fin r)) (R : D.Gluing e.toEmbedding E) (hD : TwoSide D) :
    TwoSide E := by
  have hb := full_reindex_vertices_bijective e R
  have hcard := Fintype.card_congr (Equiv.ofBijective R.vertexMap hb)
  have hE : E.components=2 := by simpa only [Fintype.card_fin,hD.1] using hcard.symm
  refine ⟨hE,?_⟩
  intro j hj
  rw [R.edge_eq j 0,R.edge_eq j 1] at hj
  have he := hb.1 hj
  cases hf : R.flip j
  · simp only [hf,Bool.false_eq_true,↓reduceIte] at he
    exact hD.2 (e j) he
  · simp only [hf,↓reduceIte] at he
    exact hD.2 (e j) he.symm

end WP.V5.CompetingCuts
