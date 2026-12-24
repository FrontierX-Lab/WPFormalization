import Papers.WP.Proof.Spectral.Dense.CuspPenalty.BranchGeometry
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.Permutation

/-! Reordering all physical cuffs preserves the original marked star types. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

universe u v w z

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical WP.V5.CompetingCuts

variable {n r : ℕ} {D E : MulticurveCutData n r}
  (e : Equiv.Perm (Fin r)) (R : D.Gluing e.toEmbedding E)

private def reindexSide (i : Fin r) : Equiv.Perm (Fin 2) :=
  if R.flip i then ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩ else Equiv.refl _

private theorem reindexSide_apply (i : Fin r) (j : Fin 2) :
    reindexSide e R i j = if R.flip i then j.rev else j := by
  cases hi : R.flip i <;> simp [reindexSide,hi]

private def reindexHalfEdge : Fin r × Fin 2 ≃ Fin r × Fin 2 :=
  (Equiv.prodCongrRight (reindexSide e R)).trans (Equiv.prodCongr e (Equiv.refl _))

private theorem reindexHalfEdge_eq (i : Fin r × Fin 2) :
    E.edgeVertex i = R.vertexMap (D.edgeVertex (reindexHalfEdge e R i)) := by
  obtain ⟨i,j⟩ := i
  change E.edgeVertex (i,j) = R.vertexMap (D.edgeVertex (e i,reindexSide e R i j))
  rw [R.edge_eq,reindexSide_apply]
  rfl

/-- Distinct actual branches remain distinct under any permutation of the
original physical cuff labels. -/
def reindexPenaltyVertex : Fin D.components ≃ Fin E.components :=
  Equiv.ofBijective R.vertexMap (full_reindex_vertices_bijective e R)

theorem reindexPenaltyVertex_genus (c : Fin D.components) :
    E.genus (reindexPenaltyVertex e R c) = D.genus c := full_reindex_genus e R c

/-- The cusp labels are preserved as a set, even for a branch with no
cusps. -/
theorem reindexPenaltyVertex_cusps (c : Fin D.components) :
    E.cuspSet {reindexPenaltyVertex e R c} = D.cuspSet {c} := by
  ext i
  simp only [MulticurveCutData.cuspSet,Finset.mem_filter,Finset.mem_univ,
    true_and,Finset.mem_singleton,R.cusp_eq]
  exact (reindexPenaltyVertex e R).injective.eq_iff

/-- All physical cuff incidences, including parallel boundaries, are
preserved individually under relabelling. -/
theorem reindexPenaltyVertex_degree (c : Fin D.components) :
    CutGraphData.degree E (reindexPenaltyVertex e R c) = CutGraphData.degree D c := by
  let f := reindexHalfEdge e R
  refine Fintype.card_congr (f.subtypeEquiv ?_)
  intro a
  rw [reindexHalfEdge_eq e R]
  exact (reindexPenaltyVertex e R).injective.eq_iff

/-- The marked star condition is independent of how the same physical
cuffs are ordered. -/
theorem reindexPenaltyVertex_root (c : Fin D.components) :
    (∀ i : Fin r, ∃! j : Fin 2, D.edgeVertex (i,j)=c) ↔
    (∀ i : Fin r, ∃! j : Fin 2, E.edgeVertex (i,j)=reindexPenaltyVertex e R c) := by
  have h (i : Fin r) : (∃! j : Fin 2, E.edgeVertex (i,j)=reindexPenaltyVertex e R c) ↔
      ∃! j : Fin 2, D.edgeVertex (e i,j)=c := by
    apply (reindexSide e R i).existsUnique_congr
    intro j
    rw [R.edge_eq,reindexSide_apply]
    exact (reindexPenaltyVertex e R).injective.eq_iff
  refine ⟨fun hD i => (h i).mpr (hD (e i)),?_⟩
  intro hE i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact (h j).mp (hE j)

/-- The source's marked central components of a fixed genus and given
number of original cusps. Several eligible roots in a single actual
cut remain different. -/
def PenaltyCentralComponents (D : MulticurveCutData n r) (h a : ℕ) :=
  {c : Fin D.components // D.genus c = h ∧ (D.cuspSet {c}).card = a ∧
    ∀ i : Fin r, ∃! j : Fin 2, D.edgeVertex (i,j)=c}

/-- This is the finite rooted reindexing on the actual orbit cuts,
using the existing functorial cut formula. -/
def actualPenaltyCentralComponentsReindex {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    (RG : MulticurveRestrictionGeometry G H T) {g : ℕ}
    (o : T.Orbit g n r) (e : Equiv.Perm (Fin r)) (h a : ℕ) :
    PenaltyCentralComponents (T.cut o) h a ≃
      PenaltyCentralComponents (T.cut (RG.restrictOrbit e.toEmbedding o)) h a := by
  let R := (RG.cut_restrict e.toEmbedding o).some
  refine (reindexPenaltyVertex e R).subtypeEquiv ?_
  intro c
  simp only [reindexPenaltyVertex_genus,reindexPenaltyVertex_cusps,reindexPenaltyVertex_root e R c]

end WP.V5.DenseGeometry
