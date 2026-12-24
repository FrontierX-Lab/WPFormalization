import Papers.WP.Proof.Geometry.FourPointMarkedProjectionDifferential
import Papers.WP.Proof.Geometry.FourPointProjectionScalars

noncomputable section
namespace WP.Geometry.ProjectiveNodal
open Set
open scoped Manifold

theorem markedMovingChartScalar_eq (i : Fin 3) (a : Fin 4) :
    markedMovingChartScalar i a = normScalarFormula i a :=
  funext (normScalarFormula_actual i a)

theorem markedMovingScalar_vertical_coefficient (a : Fin 4) (i : Fin 3) (b : SmoothBase)
    (hi : (b.val : PLine) ∈ range (basePatch i)) :
    mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) (markedMovingScalar a) (fourPointSection a (b.val : PLine))
      ((markedVerticalCoordinateAt a i (b.val : PLine) hi).symm 1).val =
      markedProjectionCoefficient i a (baseScalarChart i (b.val : PLine)) := by
  rw [markedMovingScalar_vertical_frame_derivative, markedMovingChartScalar_eq]
  exact normScalarFormula_vertical_derivative i a _ (baseScalarChart_smooth_ne_zero i b)

def markedMovingCovector (a : Fin 4) (b : PLine) : MarkedCotangent a b :=
  (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) (markedMovingScalar a) (fourPointSection a b)).comp
    (fourPointVerticalTangent (fourPointSection a b)).subtypeL

theorem markedMovingCovector_coordinate (a : Fin 4) (i : Fin 3) (b : SmoothBase)
    (hi : (b.val : PLine) ∈ range (basePatch i)) :
    markedCotangentCoordinateAt a i (b.val : PLine) hi (markedMovingCovector a (b.val : PLine)) =
      markedProjectionCoefficient i a (baseScalarChart i (b.val : PLine)) :=
  markedMovingScalar_vertical_coefficient a i b hi

/-- Exact transition of the actual tangent frames, computed from the same global projection. -/
theorem markedVerticalTransitionScalar_formula (a : Fin 4) (i j : Fin 3) (b : SmoothBase)
    (hi : (b.val : PLine) ∈ range (basePatch i)) (hj : (b.val : PLine) ∈ range (basePatch j)) :
    markedVerticalTransitionScalar a i j (b.val : PLine) hi hj =
      markedProjectionCoefficient i a (baseScalarChart i (b.val : PLine)) /
        markedProjectionCoefficient j a (baseScalarChart j (b.val : PLine)) := by
  have h := markedCotangentCoordinateAt_evaluation a j (b.val : PLine) hj
    (markedMovingCovector a (b.val : PLine)) ((markedVerticalCoordinateAt a i (b.val : PLine) hi).symm 1)
  change markedCotangentCoordinateAt a i (b.val : PLine) hi
    (markedMovingCovector a (b.val : PLine)) = _ at h
  rw [markedMovingCovector_coordinate, markedMovingCovector_coordinate] at h
  apply (eq_div_iff (markedProjectionCoefficient_ne_zero j a _ (baseScalarChart_smooth_ne_zero j b))).mpr
  exact (mul_comm _ _).trans h.symm

theorem markedKernelTransition_formula (a : Fin 4) (i j : Fin 3) (b : SmoothBase) :
    markedKernelTransition a i j (b.val : PLine) =
      markedProjectionCoefficient i a (baseScalarChart i (b.val : PLine)) /
        markedProjectionCoefficient j a (baseScalarChart j (b.val : PLine)) := by
  rw [markedKernelTransition_eq_scalar a i j _ (smooth_mem_all_basePatches i b)
    (smooth_mem_all_basePatches j b)]
  exact markedVerticalTransitionScalar_formula a i j b _ _

theorem markedCotangentCoordinate_ratio (a : Fin 4) (i j : Fin 3) (b : SmoothBase)
    (hi : (b.val : PLine) ∈ range (basePatch i)) (hj : (b.val : PLine) ∈ range (basePatch j))
    (α : MarkedCotangent a (b.val : PLine)) :
    markedCotangentCoordinateAt a j (b.val : PLine) hj α =
      (markedProjectionCoefficient j a (baseScalarChart j (b.val : PLine)) /
        markedProjectionCoefficient i a (baseScalarChart i (b.val : PLine))) *
          markedCotangentCoordinateAt a i (b.val : PLine) hi α := by
  rw [markedCotangentCoordinate_transition, markedVerticalTransitionScalar_formula, inv_div]

end WP.Geometry.ProjectiveNodal
