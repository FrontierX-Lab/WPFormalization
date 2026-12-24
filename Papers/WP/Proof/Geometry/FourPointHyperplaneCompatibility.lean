import Papers.WP.Proof.Geometry.FourPointHyperplaneGauges
import Papers.WP.Proof.Geometry.FourPointMarkedTransitionFormula

noncomputable section
namespace WP.Geometry.ProjectiveNodal
open Matrix Set
open scoped Manifold

theorem markedHyperplaneGauge_coefficient_compatibility (a : Fin 4) (i j : Fin 3) (b : SmoothBase) :
    markedHyperplaneGauge a j (b.val : PLine) *
      markedProjectionCoefficient j a (baseScalarChart j (b.val : PLine)) =
    ProjectiveLineBundle.scalarTransition (markedHyperplaneChart j) (markedHyperplaneChart i)
      (b.val : PLine) * markedHyperplaneGauge a i (b.val : PLine) *
        markedProjectionCoefficient i a (baseScalarChart i (b.val : PLine)) := by
  have hf : lineChart false (b.val : PLine) = b.val := lineChart_pointPatch false b.val
  have ht : lineChart true (b.val : PLine) = b.val⁻¹ := by
    rw [lineChart_eq_coordinates true _
      (ProjectiveLineBundle.finite_nonzero_mem_inverse_chart b.val b.property.1)]
    exact finiteValue_reciprocal_coe b.val
  have h0 := b.property.1
  fin_cases i <;> fin_cases j <;> fin_cases a <;>
    simp [markedHyperplaneGauge, baseScalarChart_smooth, markedHyperplaneGaugeFormula,
      markedProjectionCoefficient, boundaryBaseHomeomorph, reflectSmoothBase, inverseSmoothBase,
      markedHyperplaneChart, ProjectiveLineBundle.scalarTransition, hf, ht] <;>
    field_simp [h0] <;> ring

/-- The proposed corrected cotangent coordinates obey the actual O(1) transition law. -/
theorem markedHyperplaneGauge_covector_compatibility (a : Fin 4) (i j : Fin 3) (b : PLine)
    (hi : b ∈ range (basePatch i)) (hj : b ∈ range (basePatch j)) (α : MarkedCotangent a b) :
    markedHyperplaneGauge a j b * markedCotangentCoordinateAt a j b hj α =
      ProjectiveLineBundle.scalarTransition (markedHyperplaneChart j) (markedHyperplaneChart i) b *
        (markedHyperplaneGauge a i b * markedCotangentCoordinateAt a i b hi α) := by
  by_cases hij : i = j
  · subst j
    simp [ProjectiveLineBundle.scalarTransition]
  · obtain ⟨u,rfl⟩ := basePatch_overlap_smooth i j hij b hi hj
    rw [markedCotangentCoordinate_ratio a i j u hi hj α]
    have h := markedHyperplaneGauge_coefficient_compatibility a i j u
    have hn := markedProjectionCoefficient_ne_zero i a _ (baseScalarChart_smooth_ne_zero i u)
    calc
      _ = ((markedHyperplaneGauge a j (u.val : PLine) *
          markedProjectionCoefficient j a (baseScalarChart j (u.val : PLine))) /
          markedProjectionCoefficient i a (baseScalarChart i (u.val : PLine))) *
          markedCotangentCoordinateAt a i (u.val : PLine) hi α := by ring
      _ = _ := by rw [h]; field_simp [hn]

end WP.Geometry.ProjectiveNodal
