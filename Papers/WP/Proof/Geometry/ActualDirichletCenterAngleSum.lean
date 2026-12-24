import Papers.WP.Proof.Geometry.ActualDirichletStrictCycle
import Papers.WP.Proof.Geometry.CanonicalClosedDiskTriangleArea
import Papers.WP.Proof.Geometry.ActualDirichletFanArea

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- The true original Poincare center angles, computed using the actual inverse-Klein
derivative at the same original o. Ideal neighbors and the closing cyclic edge are retained. -/
theorem sum_actual_dirichlet_center_angles (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    ∑ i : Fin (dirichletVertices Γ o F).card,
      canonicalKleinAngle o (orderedDirichletVertex Γ o F hD i)
        (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) =
      2 * Real.pi := by
  have h := centerMap_center_angle_sum (three_le_dirichletVertices_card Γ hf o F hD)
    (orderedDirichletVertex Γ o F hD) (actual_dirichlet_strict_convex_cycle Γ hf o F hD)
    (klein o) (actual_dirichlet_center_strict_side Γ hf o F hD)
    (closedKleinTangentMap o) (closedKleinTangentMap_injective o)
  simpa only [canonicalKleinAngle_eq] using h

theorem dirichletCenterFanTriangle_eq_canonical (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    dirichletCenterFanTriangle Γ o F hD i = canonicalClosedDiskTriangle o
      (orderedDirichletVertex Γ o F hD i)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) := rfl

/-- Original actual quotient area is the finite sum of the proved actual mixed-triangle
defects. Neighbor-vertex angles remain separately listed; no polygon angle assembly is assumed. -/
theorem area_actual_dirichlet_eq_sum_triangle_defects (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    OrbitSurface.area Γ univ = ∑ i : Fin (dirichletVertices Γ o F).card, ENNReal.ofReal
      (Real.pi - closedDiskVertexAngle (klein o) (orderedDirichletVertex Γ o F hD i)
          (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) -
        closedDiskVertexAngle (orderedDirichletVertex Γ o F hD i) (klein o)
          (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) -
        closedDiskVertexAngle
          (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i))
            (klein o) (orderedDirichletVertex Γ o F hD i)) := by
  rw [area_univ_eq_sum_center_fan Γ hf o F hD]
  apply Finset.sum_congr rfl
  intro i _
  rw [dirichletCenterFanTriangle_eq_canonical]
  have hnorm (j : Fin (dirichletVertices Γ o F).card) :
      ‖orderedDirichletVertex Γ o F hD j‖ ≤ 1 :=
    dirichletVertices_norm_le_one Γ hf o F hD _ (dirichletVertexEnumeration Γ o F hD j).2
  apply volume_canonicalClosedDiskTriangle_angle_defect o _ _ (hnorm i) (hnorm _)
  have h := actual_dirichlet_center_strict_side Γ hf o F hD i
  rw [← WP.Geometry.EuclideanConvexFan.orient_cyclic] at h
  exact h.ne'

/-- Same original arbitrary discrete/free finite-area group and same actual eighth-core
center/comparison data produce the actual2π center-angle conclusion. -/
theorem exists_actual_dirichlet_center_angle_sum (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8) ∧
      ∃ F : Finset Γ, ∃ hD : dirichletCell Γ o = finiteDirichletRegion Γ o F,
        ∑ i : Fin (dirichletVertices Γ o F).card,
          canonicalKleinAngle o (orderedDirichletVertex Γ o F hD i)
            (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) =
          2 * Real.pi := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_global_klein_polygon Γ hf
  exact ⟨o, ho, F, hD, sum_actual_dirichlet_center_angles Γ hf o F hD⟩

end WP.Geometry.HyperbolicDirichlet
