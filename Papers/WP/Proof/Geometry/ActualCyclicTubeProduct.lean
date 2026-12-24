import Papers.WP.Proof.Geometry.ActualFiniteCutBoundaryCircleSum

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

open Classification
variable (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
variable [DiscreteTopology (Subgroup.zpowers A)]

/-- Exact actual tube membership in the already proved whole cyclic quotient coordinates. -/
theorem cyclicTube_coordinate_iff (w : ℝ) (p : OrbitSurface (Subgroup.zpowers A)) :
    p ∈ cyclicTube A hA w ↔
      (quotientHomeomorph A hA p).1 ∈ Ioo (-Real.sinh w) (Real.sinh w) := by
  obtain ⟨v, rfl⟩ := OrbitSurface.projection_surjective (Subgroup.zpowers A) p
  change Metric.infDist _ _ < w ↔ _
  rw [infDist_cyclic_axis, quotientHomeomorph_projection]
  rw [← Real.sinh_lt_sinh, Real.sinh_arsinh, abs_lt]
  rfl

/-- A genuine whole product chart of the actual cyclic metric tube, not a new tube carrier. -/
def cyclicTubeProduct (w : ℝ) : cyclicTube A hA w ≃ₜ
    Ioo (-Real.sinh w) (Real.sinh w) × AddCircle (translationLength A) where
  toFun p :=
    (⟨(quotientHomeomorph A hA p.val).1,
      (cyclicTube_coordinate_iff A hA w p.val).mp p.property⟩,
      (quotientHomeomorph A hA p.val).2)
  invFun q :=
    ⟨(quotientHomeomorph A hA).symm (q.1.val, q.2),
      (cyclicTube_coordinate_iff A hA w _).mpr (by
        rw [(quotientHomeomorph A hA).apply_symm_apply]
        exact q.1.property)⟩
  left_inv p := by
    apply Subtype.ext
    exact (quotientHomeomorph A hA).symm_apply_apply p.val
  right_inv q := by
    simp only [(quotientHomeomorph A hA).apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

omit [DiscreteTopology (Subgroup.zpowers A)] in
theorem coordinates_hyperbolicAxis (t : ℝ) :
    coordinates A hA (hyperbolicAxis A hA t) = (0, t) := by
  change planeCoordinates ((conjugator A hA)⁻¹ • (conjugator A hA • axis t)) = _
  rw [inv_smul_smul]
  apply Prod.ext <;> simp [planeCoordinates, axis_re, axis_im]

/-- The actual cyclic projected axis is exactly the zero section of the genuine whole product. -/
theorem cyclicTubeProduct_zero_iff (w : ℝ) (p : cyclicTube A hA w) :
    p.val ∈ OrbitSurface.projection (Subgroup.zpowers A) '' range (hyperbolicAxis A hA) ↔
      ((cyclicTubeProduct A hA w p).1 : ℝ) = 0 := by
  constructor
  · rintro ⟨v, ⟨t, rfl⟩, hv⟩
    change (quotientHomeomorph A hA p.val).1 = 0
    rw [← hv, quotientHomeomorph_projection, coordinates_hyperbolicAxis]
  · intro hp
    obtain ⟨v, hv⟩ := OrbitSurface.projection_surjective (Subgroup.zpowers A) p.val
    have hv0 : (coordinates A hA v).1 = 0 := by
      change (quotientHomeomorph A hA p.val).1 = 0 at hp
      rwa [← hv, quotientHomeomorph_projection] at hp
    have haxis : v = hyperbolicAxis A hA (coordinates A hA v).2 := by
      apply (coordinates A hA).injective
      rw [coordinates_hyperbolicAxis, ← hv0]
    exact ⟨v, ⟨(coordinates A hA v).2, haxis.symm⟩, hv⟩

/-- Both the raw cyclic chart and its full inverse retain the original quotient formula. -/
theorem cyclicTubeProduct_whole_forward (w : ℝ) :
    (fun p : cyclicTube A hA w =>
      (((cyclicTubeProduct A hA w p).1 : ℝ), (cyclicTubeProduct A hA w p).2)) =
      fun p => quotientHomeomorph A hA p.val := rfl

/-- The actual zero-slope retraction, using the full inverse of the same product chart. -/
def cyclicTubeCollapse (w : ℝ) (hw : 0 < w) : C(cyclicTube A hA w, cyclicTube A hA w) where
  toFun p := (cyclicTubeProduct A hA w).symm
    (⟨0, neg_neg_of_pos (Real.sinh_pos_iff.mpr hw), Real.sinh_pos_iff.mpr hw⟩,
      (cyclicTubeProduct A hA w p).2)
  continuous_toFun := by fun_prop

/-- Concrete slope contraction on the ACTUAL cyclic tube; every angular coordinate is fixed. -/
def cyclicTubeContraction (w : ℝ) (hw : 0 < w) :
    (ContinuousMap.id (cyclicTube A hA w)).Homotopy (cyclicTubeCollapse A hA w hw) where
  toFun p := (cyclicTubeProduct A hA w).symm
    (⟨(1 - (p.1 : ℝ)) * ((cyclicTubeProduct A hA w p.2).1 : ℝ), by
      have hx := (cyclicTubeProduct A hA w p.2).1.property
      have ht := p.1.property
      apply abs_lt.mp
      calc
        |(1 - (p.1 : ℝ)) * ((cyclicTubeProduct A hA w p.2).1 : ℝ)| =
            (1 - (p.1 : ℝ)) * |((cyclicTubeProduct A hA w p.2).1 : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
        _ ≤ |((cyclicTubeProduct A hA w p.2).1 : ℝ)| :=
          mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])
        _ < Real.sinh w := abs_lt.mpr hx⟩,
      (cyclicTubeProduct A hA w p.2).2)
  continuous_toFun := by fun_prop
  map_zero_left p := by
    change (cyclicTubeProduct A hA w).symm _ = p
    convert (cyclicTubeProduct A hA w).symm_apply_apply p using 2
    simp
  map_one_left p := by
    change (cyclicTubeProduct A hA w).symm _ = (cyclicTubeProduct A hA w).symm _
    congr 2
    apply Subtype.ext
    simp

/-- This is a strong retraction on the true projected axis, not an assumed normal projection. -/
theorem cyclicTubeContraction_fixed (w : ℝ) (hw : 0 < w)
    (p : cyclicTube A hA w)
    (hp : p.val ∈ OrbitSurface.projection (Subgroup.zpowers A) ''
      range (hyperbolicAxis A hA)) (s : unitInterval) :
    cyclicTubeContraction A hA w hw (s, p) = p := by
  have hx := (cyclicTubeProduct_zero_iff A hA w p).mp hp
  change (cyclicTubeProduct A hA w).symm _ = p
  convert (cyclicTubeProduct A hA w).symm_apply_apply p using 2
  apply Prod.ext
  · apply Subtype.ext
    simp only [hx, mul_zero]
  · rfl

end WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
