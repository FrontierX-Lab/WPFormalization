import Papers.WP.Proof.Local.GenuineCutModuli.ActualJointSideTransport

/-! Preserve the entire labelled descriptor of a fixed complementary chamber. -/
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

open private WP.V5.Critical.DisjointPants.RefinedComponent.labelVertex
  WP.V5.Critical.DisjointPants.RefinedComponent.labelMap
  WP.V5.Critical.DisjointPants.RefinedComponent.oldSide
  WP.V5.Critical.DisjointPants.RefinedComponent.endIndex from
  Papers.WP.Proof.Critical.DisjointPants.MovingEdgeRefinedComponent

def jointVertexReorder :
    Fin (descriptor R c).components ≃ Fin (descriptor S c).components :=
  let V := Equiv.ofBijective L.vertexMap (full_reindex_vertices_bijective σ L)
  let F : Vertex R c ≃ Vertex S c :=
    V.subtypeEquiv (fun v => by
      change R.vertexMap v = c ↔ S.vertexMap (L.vertexMap v) = c
      rw [joint_reorder_preserves_old_vertices o q q' R S σ L])
  (Fintype.equivFin (Vertex R c)).symm.trans (F.trans (Fintype.equivFin (Vertex S c)))

theorem joint_vertex_readout (a : Fin (descriptor R c).components) :
    fineVertex S c (jointVertexReorder o q q' R S σ L c a) = L.vertexMap (fineVertex R c a) := by
  let V := Equiv.ofBijective L.vertexMap (full_reindex_vertices_bijective σ L)
  let F : Vertex R c ≃ Vertex S c :=
    V.subtypeEquiv (fun v => by
      change R.vertexMap v = c ↔ S.vertexMap (L.vertexMap v) = c
      rw [joint_reorder_preserves_old_vertices o q q' R S σ L])
  exact congrArg Subtype.val ((Fintype.equivFin (Vertex S c)).symm_apply_apply
    (F ((Fintype.equivFin (Vertex R c)).symm a)))

theorem joint_cusp_readout (hσ : ∀ i, σ (ι' i) = ι i)
    (i : Fin ((T.cut o.val).boundaryCount c)) :
    L.vertexMap (fineVertex R c ((descriptor R c).cuspVertex i)) =
      fineVertex S c ((descriptor S c).cuspVertex i) := by
  simp only [fineVertex, descriptor, Equiv.apply_symm_apply]
  cases WP.V5.Critical.DisjointPants.RefinedComponent.endIndex (E := T.cut o.val) c i with
  | inl j => exact (L.cusp_eq j.val).symm
  | inr e => exact joint_reorder_preserves_old_sides o q q' R S σ L hσ e.val.1 e.val.2

end WP.V5.Stage1.LiteralCutTransplant
