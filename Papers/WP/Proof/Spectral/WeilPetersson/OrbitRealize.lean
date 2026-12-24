import Papers.WP.Proof.Spectral.WeilPetersson.OrbitEuler

/-! Realizing a contracted cut diagram in the original orbit catalogue. -/

noncomputable section
set_option autoImplicit false
open Function Finset

namespace WP.External.MulticurveCutData

variable {n r q : ℕ} {D : MulticurveCutData n r} {ι : Fin q ↪ Fin r}

def Gluing.relabelCoarse {E F : MulticurveCutData n q}
    (G : D.Gluing ι E) (f : E.Isomorphism F) : D.Gluing ι F where
  vertexMap := f.vertexEquiv ∘ G.vertexMap
  vertex_surjective := f.vertexEquiv.surjective.comp G.vertex_surjective
  flip i := G.flip i ^^ f.flip i
  cusp_eq i := (f.cusp_eq i).symm.trans (congrArg f.vertexEquiv (G.cusp_eq i))
  edge_eq i j := by
    have h := f.edge_eq i (if f.flip i then j.rev else j)
    rw [G.edge_eq] at h
    cases h' : f.flip i <;> cases h'' : G.flip i <;>
      simpa [h', h''] using h.symm
  deleted_same_vertex i hi := congrArg f.vertexEquiv (G.deleted_same_vertex i hi)
  fiber_connected _ _ h := G.fiber_connected _ _ (f.vertexEquiv.injective h)
  genus_euler c := by
    obtain ⟨v,rfl⟩ := f.vertexEquiv.surjective c
    rw [f.genus_eq]
    simp only [comp_apply, f.vertexEquiv.injective.eq_iff]
    exact G.genus_euler v

end WP.External.MulticurveCutData

namespace WP.External.MulticurveTopology

open MulticurveCutData

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (T : MulticurveTopology.{u, v, w, z} G H)
  {g n r q : ℕ}

theorem cut_source_stable (o : T.Orbit g n r) : Stable g n := by
  let D := T.cut o
  have hc : 0 < D.components := by
    simpa only [card_univ, Fintype.card_fin] using Finset.card_pos.mpr (T.cut_connected o).1
  have hs : (∑ _a : Fin D.components, 3) ≤
      ∑ a, (2 * D.genus a + D.boundaryCount a) :=
    sum_le_sum fun a _ => T.cut_stable o a
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    sum_add_distrib,← Finset.mul_sum,D.sum_boundaryCount] at hs
  have he : (∑ a, D.genus a) + r + 1 = g + D.components := T.cut_euler o
  unfold Stable
  omega

theorem exists_coarse_orbit (ι : Fin q ↪ Fin r) (o : T.Orbit g n r) :
    ∃ a : T.Orbit g n q, Nonempty ((T.cut o).Gluing ι (T.cut a)) := by
  obtain ⟨p⟩ := DeletedPartition.exists_partition (T.cut o) ι
  obtain ⟨a,⟨f⟩⟩ := T.cut_realizes (g := g) p.coarse (p.coarse_stable (T.cut_stable o))
    (p.coarse_connected (T.cut_connected o)) (p.coarse_euler (T.cut_euler o))
  exact ⟨a,⟨p.gluing.relabelCoarse f⟩⟩

end WP.External.MulticurveTopology
