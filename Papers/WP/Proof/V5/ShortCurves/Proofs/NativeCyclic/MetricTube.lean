import Papers.WP.Proof.V5.ShortCurves.Proofs.NativeCyclic.TubeImage
import Papers.WP.Proof.Geometry.CyclicCollarArea

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.NativeCyclic
open WP.External.HyperbolicPacking Set Metric
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates

/-- The cyclic metric tube is exactly the projection of the genuine upstairs
axis tube, under the actual proved cyclic Poincare quotient metric. -/
lemma cyclic_projection_metric_tube (M : SL(2, ℝ)) (hH : 2 < |Matrix.trace M.val|) (w : ℝ) :
    let := cyclic_discreteTopology M hH
    let := cyclic_isCancelSMul M hH
    OrbitSurface.projection (Subgroup.zpowers M) ''
      {z : ℍ | infDist z (range (hyperbolicAxis M hH)) < w} = cyclicTube M hH w := by
  let := cyclic_discreteTopology M hH
  let := cyclic_isCancelSMul M hH
  have hd (z : ℍ) :
      infDist (OrbitSurface.projection (Subgroup.zpowers M) z)
        (OrbitSurface.projection (Subgroup.zpowers M) '' range (hyperbolicAxis M hH)) =
      infDist z (range (hyperbolicAxis M hH)) :=
    OrbitSurface.infDist_projection_image_eq (Subgroup.zpowers M) _ (range_nonempty _)
      (hyperbolicAxis_range_invariant M hH) z
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    change infDist _ _ < w
    rw [hd]
    exact hz
  · intro hp
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective (Subgroup.zpowers M) p
    change infDist _ _ < w at hp
    rw [hd] at hp
    exact ⟨z,hp,rfl⟩

/-- Exact same-source metric tube image for the original primitive. The
cyclic metric, axis, period, projection and source trace are all fixed; no
inclusion embedding, new metric or desired crossing field is supplied. -/
theorem cyclic_primitive_metric_tube_image (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (C : PrimitiveGeometry.{u,v} S) (γ : C.Primitive) (M : SL(2, ℝ))
    (hM : ∀ z : ℍ, (C.representative γ).deck.val z = M • z) (w : ℝ) :
    let hH := WP.V5.Stage1.CollarExcursions.actual_primitive_matrix_hyperbolic S C γ M hM
    let := cyclic_discreteTopology M hH
    let := cyclic_isCancelSMul M hH
    cyclicToSource S hc (C.representative γ).deck M hM '' cyclicTube M hH w =
      {p : S.Point | infDist p (C.trace γ) < w} := by
  dsimp only
  let hH := WP.V5.Stage1.CollarExcursions.actual_primitive_matrix_hyperbolic S C γ M hM
  let := cyclic_discreteTopology M hH
  let := cyclic_isCancelSMul M hH
  rw [←cyclic_projection_metric_tube M hH w,Set.image_image]
  have he := actual_source_tube_image S hc (range (hyperbolicAxis M hH)) (range_nonempty _) w
  have htrace := (WP.V5.Stage1.CollarExcursions.actual_primitive_matrix_identification S C γ M hM).2
  rw [←htrace] at he
  exact he

end WP.V5.Stage1.NativeCyclic
