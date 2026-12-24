import Papers.WP.Proof.V5.ShortCurves.Proofs.NativeCyclic.Projection
import Papers.WP.Proof.Geometry.HyperbolicAxisClassification

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.NativeCyclic
open WP.External.HyperbolicPacking Set Metric
open WP.Geometry.HyperbolicModel

/-- Exact image of the actual upstairs metric tube under the fixed original
source projection. This does not assert tube injectivity or an embedding. -/
theorem actual_source_tube_image (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (A : Set ℍ) (hA : A.Nonempty) (w : ℝ) :
    S.project '' {z : ℍ | infDist z A < w} =
      {p : S.Point | infDist p (S.project '' A) < w} := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨q,hq,hzq⟩ := (infDist_lt_iff hA).mp hz
    exact ((infDist_le_dist_of_mem (Set.mem_image_of_mem S.project hq)).trans
      (S.project_dist_le hc z q)).trans_lt hzq
  · intro hp
    obtain ⟨_,⟨q,hq,rfl⟩,hdist⟩ := (infDist_lt_iff (hA.image S.project)).mp hp
    have hpball : p ∈ S.project '' ball q w := by
      rw [S.project_image_ball hc q w]
      exact hdist
    obtain ⟨z,hz,hzp⟩ := hpball
    exact ⟨z,(infDist_le_dist_of_mem hq).trans_lt hz,hzp⟩

/-- The actual source primitive trace is exactly the image of the same
positive-period cyclic matrix axis under the constructed cyclic map. -/
theorem cyclic_primitive_axis_image (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (C : PrimitiveGeometry.{u,v} S) (γ : C.Primitive) (M : SL(2, ℝ))
    (hM : ∀ z : ℍ, (C.representative γ).deck.val z = M • z) :
    cyclicToSource S hc (C.representative γ).deck M hM ''
      (OrbitSurface.projection (Subgroup.zpowers M) '' Set.range
        (Axial.Classification.hyperbolicAxis M
          (WP.V5.Stage1.CollarExcursions.actual_primitive_matrix_hyperbolic S C γ M hM))) =
      C.trace γ := by
  rw [Set.image_image]
  exact (WP.V5.Stage1.CollarExcursions.actual_primitive_matrix_identification S C γ M hM).2.symm

/-- The corresponding actual cyclic projected tube has precisely the
original physical source core-tube image, with no metric rescaling. -/
theorem cyclic_primitive_projected_tube_image (S : QuotientSurface.{u})
    (hc : S.domain = univ) (C : PrimitiveGeometry.{u,v} S) (γ : C.Primitive)
    (M : SL(2, ℝ)) (hM : ∀ z : ℍ, (C.representative γ).deck.val z = M • z) (w : ℝ) :
    cyclicToSource S hc (C.representative γ).deck M hM ''
      (OrbitSurface.projection (Subgroup.zpowers M) ''
        {z : ℍ | infDist z (Set.range (C.representative γ).axis) < w}) =
      {p : S.Point | infDist p (C.trace γ) < w} := by
  rw [Set.image_image]
  exact actual_source_tube_image S hc _ (Set.range_nonempty _) w

end WP.V5.Stage1.NativeCyclic
