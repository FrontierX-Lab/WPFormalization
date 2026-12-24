import Papers.WP.Proof.Local.GenuineCutModuli.ActualComplementEdgeOrder
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.Permutation

/-! Realize the refined component with precisely the labels and order of K.11. -/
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
open private relativeEdgesInOrder from
  Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeFixedBorderOrbitCount
open private reindexRelativeEnds_boundaryCount from
  Papers.WP.Proof.Critical.DisjointPants.MovingEdgeCanonicalRelativeEnds

theorem actual_relative_orbit_reordering (RG : MulticurveRestrictionGeometry G H T)
    {N m : ℕ} (D : MulticurveCutData N m) (a : T.Orbit g N m)
    (I : D.Isomorphism (T.cut a)) (e : Fin r ≃ Fin m) :
    ∃ b : T.Orbit g N r, Nonempty ((relativeEdgesInOrder D e).Isomorphism (T.cut b)) := by
  have he : r = m := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst m
  let b := RG.restrictOrbit e.toEmbedding a
  obtain ⟨R⟩ := RG.cut_restrict e.toEmbedding a
  let V : Fin (T.cut a).components ≃ Fin (T.cut b).components :=
    Equiv.ofBijective R.vertexMap (full_reindex_vertices_bijective e R)
  refine ⟨b, ⟨⟨I.vertexEquiv.trans V, fun i => (I.flip (e i)) ^^ (R.flip i), ?_, ?_, ?_⟩⟩⟩
  · intro x
    exact (full_reindex_genus e R (I.vertexEquiv x)).trans (I.genus_eq x)
  · intro i
    exact (congrArg R.vertexMap (I.cusp_eq i)).trans (R.cusp_eq i).symm
  · intro i j
    change R.vertexMap (I.vertexEquiv (D.edgeVertex (e i, j))) =
      (T.cut (RG.restrictOrbit e.toEmbedding a)).edgeVertex
        (i, if (I.flip (e i)) ^^ (R.flip i) then j.rev else j)
    rw [I.edge_eq, R.edge_eq]
    cases hi : I.flip (e i) <;> cases hr : R.flip i <;> simp

set_option maxHeartbeats 3000000 in
-- Reindex both the boundary labels and the new edges of the refined descriptor.
theorem actual_fixed_border_ordered_descriptor (RG : MulticurveRestrictionGeometry G H T)
    (o : PantsStarOrbit T g n k) (hn : 2 * k ≤ n)
    (q : T.Orbit g n (k + r)) (R : (T.cut q).Gluing (retainedOldSlots k r) (T.cut o.val)) :
    let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
    let Q := RefinedComponent.descriptor R c
    ∃ (a : T.Orbit g (n - k) r) (e : Fin r ≃ Fin (Fintype.card (RefinedComponent.Edge R c))),
      Nonempty ((relativeEdgesInOrder (reindexRelativeEnds Q
        (pantsStarRelativeComplementLabels T o hn c rfl)) e).Isomorphism (T.cut a)) ∧
      ∀ i, ((Fintype.equivFin (RefinedComponent.Edge R c)).symm (e i)).val = Fin.natAdd k i := by
  intro c Q
  let Z := pantsStarRelativeComplementLabels T o hn c rfl
  let Q' := reindexRelativeEnds Q Z
  have hStable := RefinedComponent.descriptor_stable R c (T.cut_stable q)
  have hStable' (a : Fin Q'.components) : Stable (Q'.genus a) (Q'.boundaryCount a) := by
    rw [reindexRelativeEnds_boundaryCount Q Z a]
    exact hStable a
  have hGenus : (T.cut o.val).genus c = g :=
    ((pantsOrbitLabelIso T o).genus_eq _).trans (by simp [pantsCutGraph])
  have he := RefinedComponent.descriptor_genus_euler R c
  rw [hGenus] at he
  obtain ⟨a, ⟨I⟩⟩ := T.cut_realizes Q' hStable' (RefinedComponent.descriptor_connected R c) he
  obtain ⟨e, he⟩ := pants_refinement_order_equiv o q R
  obtain ⟨b, hb⟩ := actual_relative_orbit_reordering RG Q' a I e
  exact ⟨b, e, hb, he⟩

end WP.V5.Stage1.LiteralCutTransplant
