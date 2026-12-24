import Papers.WP.Proof.Geometry.ActualEndpointAngleSum
import Papers.WP.Proof.Geometry.CanonicalTriangleDefectNonnegative

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicDirichlet

/-- Each original actual fan triangle has a nonnegative ordinary real defect, including
both mixed endpoint orders and two ideal endpoints. -/
theorem actual_dirichlet_triangle_defect_nonneg (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    0 ≤ closedDiskTriangleDefect o (orderedDirichletVertex Γ o F hD i)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) := by
  have hnorm (j : Fin (dirichletVertices Γ o F).card) :
      ‖orderedDirichletVertex Γ o F hD j‖ ≤ 1 :=
    dirichletVertices_norm_le_one Γ hf o F hD _ (dirichletVertexEnumeration Γ o F hD j).2
  apply closedDiskTriangleDefect_nonneg o _ _ (hnorm i) (hnorm _)
  have h := actual_dirichlet_center_strict_side Γ hf o F hD i
  rw [← orient_cyclic] at h
  exact h.ne'

/-- Actual2π center angles and the true vertexwise endpoint assembly compute the real
sum before any ENNReal.ofReal operation. -/
theorem sum_actual_dirichlet_triangle_defects (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    ∑ i : Fin (dirichletVertices Γ o F).card,
      closedDiskTriangleDefect o (orderedDirichletVertex Γ o F hD i)
        (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) =
      ((dirichletVertices Γ o F).card - 2 : ℝ) * Real.pi -
        ∑ i, actualDirichletVertexAngle Γ o F hD i := by
  have he := sum_actual_dirichlet_endpoint_angles Γ hf o F hD
  rw [Finset.sum_add_distrib] at he
  simp only [closedDiskTriangleDefect, closedDiskVertexAngle_klein, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_actual_dirichlet_center_angles Γ hf o F hD]
  linarith

/-- The total real polygon defect is nonnegative by the proved nonnegativity of each
actual mixed triangle, rather than by an ofReal area equality. -/
theorem actual_dirichlet_polygon_defect_nonneg (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    0 ≤ ((dirichletVertices Γ o F).card - 2 : ℝ) * Real.pi -
      ∑ i, actualDirichletVertexAngle Γ o F hD i := by
  rw [← sum_actual_dirichlet_triangle_defects Γ hf o F hD]
  exact Finset.sum_nonneg fun i _ => actual_dirichlet_triangle_defect_nonneg Γ hf o F hD i

/-- Original actual area equals the genuine mixed finite/ideal polygon defect, on the
same full original V and original cyclic closing edge. -/
theorem area_actual_dirichlet_polygon (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    OrbitSurface.area Γ univ = ENNReal.ofReal
      (((dirichletVertices Γ o F).card - 2 : ℝ) * Real.pi -
        ∑ i, actualDirichletVertexAngle Γ o F hD i) := by
  rw [area_actual_dirichlet_eq_sum_triangle_defects Γ hf o F hD]
  change (∑ i : Fin (dirichletVertices Γ o F).card, ENNReal.ofReal
    (closedDiskTriangleDefect o (orderedDirichletVertex Γ o F hD i)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)))) = _
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun i _ => actual_dirichlet_triangle_defect_nonneg Γ hf o F hD i)]
  rw [sum_actual_dirichlet_triangle_defects Γ hf o F hD]

/-- The same formula for the original Poincare volume of the actual Dirichlet cell. -/
theorem volume_actual_dirichlet_polygon (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    volume (dirichletCell Γ o) = ENNReal.ofReal
      (((dirichletVertices Γ o F).card - 2 : ℝ) * Real.pi -
        ∑ i, actualDirichletVertexAngle Γ o F hD i) := by
  rw [← area_univ_eq_volume_dirichletCell Γ o]
  exact area_actual_dirichlet_polygon Γ hf o F hD

theorem toReal_area_actual_dirichlet_polygon (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    (OrbitSurface.area Γ univ).toReal =
      ((dirichletVertices Γ o F).card - 2 : ℝ) * Real.pi -
        ∑ i, actualDirichletVertexAngle Γ o F hD i := by
  rw [area_actual_dirichlet_polygon Γ hf o F hD,
    ENNReal.toReal_ofReal (actual_dirichlet_polygon_defect_nonneg Γ hf o F hD)]

/-- No new geometric interface input: the original normal hypotheses construct an actual
core center and finite comparison set supporting this very polygon-area formula. -/
theorem exists_actual_dirichlet_polygon_area (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8) ∧
      ∃ F : Finset Γ, ∃ hD : dirichletCell Γ o = finiteDirichletRegion Γ o F,
        OrbitSurface.area Γ univ = ENNReal.ofReal
          (((dirichletVertices Γ o F).card - 2 : ℝ) * Real.pi -
            ∑ i, actualDirichletVertexAngle Γ o F hD i) := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_global_klein_polygon Γ hf
  exact ⟨o, ho, F, hD, area_actual_dirichlet_polygon Γ hf o F hD⟩

end WP.Geometry.HyperbolicDirichlet
