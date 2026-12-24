import Papers.WP.Proof.Local.GenuineCutModuli.ActualJointEndTransport

/-! A full reordering preserves the ordered relative graph at its original ends. -/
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

open RefinedComponent
variable (o : PantsStarOrbit T g n k) (q q' : T.Orbit g n r) {ι ι' : Fin k ↪ Fin r}
  (R : (T.cut q).Gluing ι (T.cut o.val)) (S : (T.cut q').Gluing ι' (T.cut o.val))
  (σ : Equiv.Perm (Fin r)) (L : (T.cut q).Gluing σ.toEmbedding (T.cut q'))
  (c : Fin (T.cut o.val).components)
open private relativeEdgesInOrder from
  Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeFixedBorderOrbitCount

theorem actual_fine_vertex_injective : Injective (fineVertex R c) := by
  intro u v h
  apply (Fintype.equivFin (Vertex R c)).symm.injective
  exact Subtype.ext h

include L

set_option maxHeartbeats 1300000 in
-- The two independently indexed edge fibres have different dependent cardinalities.
theorem joint_ordered_relative_isomorphism {s N : ℕ}
    (hσ : ∀ i, σ (ι' i) = ι i) (Z : Fin N ≃ Fin ((T.cut o.val).boundaryCount c))
    (e : Fin s ≃ Fin (Fintype.card (Edge R c)))
    (e' : Fin s ≃ Fin (Fintype.card (Edge S c)))
    (he : ∀ i, σ ((Fintype.equivFin (Edge S c)).symm (e' i)).val =
      ((Fintype.equivFin (Edge R c)).symm (e i)).val) :
    Nonempty ((relativeEdgesInOrder (reindexRelativeEnds (descriptor R c) Z) e).Isomorphism
      (relativeEdgesInOrder (reindexRelativeEnds (descriptor S c) Z) e')) := by
  let V := jointVertexReorder o q q' R S σ L c
  let f := fun i => L.flip ((Fintype.equivFin (Edge S c)).symm (e' i)).val
  refine ⟨⟨V, f, ?_, ?_, ?_⟩⟩
  · intro v
    change (T.cut q').genus (fineVertex S c (V v)) = (T.cut q).genus (fineVertex R c v)
    rw [show fineVertex S c (V v) = L.vertexMap (fineVertex R c v) from
      joint_vertex_readout o q q' R S σ L c v]
    exact full_reindex_genus σ L _
  · intro j
    change V ((descriptor R c).cuspVertex (Z j)) = (descriptor S c).cuspVertex (Z j)
    apply actual_fine_vertex_injective o q' S c
    unfold V
    rw [joint_vertex_readout]
    exact joint_cusp_readout o q q' R S σ L c hσ _
  · intro i j
    change V ((descriptor R c).edgeVertex (e i, j)) =
      (descriptor S c).edgeVertex (e' i, if f i then j.rev else j)
    apply actual_fine_vertex_injective o q' S c
    unfold V
    rw [joint_vertex_readout]
    simp only [fineVertex, descriptor, Equiv.apply_symm_apply]
    let t := ((Fintype.equivFin (Edge S c)).symm (e' i)).val
    change L.vertexMap ((T.cut q).edgeVertex
      (((Fintype.equivFin (Edge R c)).symm (e i)).val, j)) =
        (T.cut q').edgeVertex (t, if L.flip t then j.rev else j)
    rw [← he i, L.edge_eq]
    change L.vertexMap ((T.cut q).edgeVertex (σ t, j)) =
      L.vertexMap ((T.cut q).edgeVertex (σ t, _))
    cases h : L.flip t <;> simp

end WP.V5.Stage1.LiteralCutTransplant
