import Papers.WP.Proof.Local.GenuineCutModuli.ActualComplementOrbitImage

/-! Each old leaf is pinned by its actual cusps through any joint cut ordering. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ENNReal
namespace WP.V5.Stage1.LiteralCutTransplant
open WP WP.External WP.RandomGeometry WP.Critical WP.Critical.PantsCluster
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Critical.DisjointPants WP.V5.Stage1.BorderedClassics
open WP.V5.Stage1.TrueCutExpectation WP.V5.Stage1.MovingEdgeBoundaryCost

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u, v, w, z} G H} {g n k r : ℕ}

open WP.V5.CompetingCuts

theorem old_pants_exact_leaf (o : PantsStarOrbit T g n k)
    (c : Fin (T.cut o.val).components)
    (hc : c ≠ (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))) :
    ∃ j, PantsLeafData (T.cut o.val) j c := by
  let I := pantsOrbitLabelIso T o
  let f := pantsOrbitLabel T o
  let b := I.vertexEquiv.symm c
  have hb : I.vertexEquiv b = c := I.vertexEquiv.apply_symm_apply c
  obtain ⟨j,hj⟩ : ∃ j : Fin k, j.succ = b := by
    refine ⟨b.pred ?_, Fin.succ_pred _ _⟩
    exact fun he => hc (hb.symm.trans (congrArg I.vertexEquiv he))
  have he : I.vertexEquiv j.succ = c := (congrArg I.vertexEquiv hj).trans hb
  have hP := pantsStar_leafData g n k f j
  have hs : I.vertices {j.succ} = {c} := by simp [MulticurveCutData.Isomorphism.vertices, he]
  refine ⟨j, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [←he, I.genus_eq]
    exact hP.genus_zero
  · rw [←hs, I.cuspSet_vertices]
    exact hP.two_cusps
  · rw [←hs, I.internalEdges_vertices]
    exact hP.no_internal
  · rw [←hs, I.crossingEdges_vertices]
    exact hP.crossing

private theorem leaf_vertex_label (o : PantsStarOrbit T g n k)
    (q : T.Orbit g n r) {ι : Fin k ↪ Fin r}
    (R : (T.cut q).Gluing ι (T.cut o.val)) (v : Fin (T.cut q).components)
    (hv : R.vertexMap v ≠ (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))) :
    ∃ i, (T.cut q).cuspVertex i = v := by
  classical
  obtain ⟨j, hj⟩ := old_pants_exact_leaf o _ hv
  obtain ⟨a, ha, hp, _⟩ := moving_witness_pants_leaf_unchanged R (T.cut_stable q) j _ hj
  have h : v = a := (ha _).mp rfl
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (hp.two_cusps.symm ▸ (by decide : 0 < 2) :
    0 < ((T.cut q).cuspSet {a}).card)
  refine ⟨i, ?_⟩
  simpa [MulticurveCutData.cuspSet, h] using hi

theorem joint_reorder_preserves_old_vertices (o : PantsStarOrbit T g n k)
    (q q' : T.Orbit g n r) {ι ι' : Fin k ↪ Fin r}
    (R : (T.cut q).Gluing ι (T.cut o.val)) (S : (T.cut q').Gluing ι' (T.cut o.val))
    (σ : Equiv.Perm (Fin r)) (L : (T.cut q).Gluing σ.toEmbedding (T.cut q'))
    (v : Fin (T.cut q).components) :
    S.vertexMap (L.vertexMap v) = R.vertexMap v := by
  let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
  by_cases h : ∃ i, (T.cut q).cuspVertex i = v
  · obtain ⟨i, rfl⟩ := h
    rw [← L.cusp_eq, ← S.cusp_eq, ← R.cusp_eq]
  have hr : R.vertexMap v = c := by
    by_contra hv
    exact h (leaf_vertex_label o q R v hv)
  rw [hr]
  by_contra hv
  obtain ⟨i, hi⟩ := leaf_vertex_label o q' S _ hv
  rw [L.cusp_eq] at hi
  exact h ⟨i, (full_reindex_vertices_bijective σ L).1 hi⟩

end WP.V5.Stage1.LiteralCutTransplant
