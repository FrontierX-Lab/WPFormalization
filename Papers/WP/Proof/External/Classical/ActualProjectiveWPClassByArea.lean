import Papers.WP.Proof.External.Classical.ActualMarkedLogarithmicClasses

/-! Detect a WP class in complex dimension one by its actual chart integral.
Only the zero-degree component and the area are used. No representative
of a hyperbolic form is postulated here. -/

noncomputable section
set_option autoImplicit false

namespace WP.External.TopPairing

open WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
open WP.Geometry.ProjectiveRealCohomology WP.Geometry.ProjectiveCohomologyComputation
open WP.Geometry.ProjectiveStokes WP.Geometry.ProjectiveDeRham WP.Geometry.ProjectiveWedge
open WP.V5.GenuineChildCut.OneBoundary MeasureTheory
open scoped ENNReal

attribute [local instance] complexStableOnePointCohomologyCommRing

/-- On the actual projective line, equality to a square-zero class can
be tested by the integral of the chart density, even in total cohomology. -/
theorem projectiveClass_eq_iff_density (a : realProjectiveDGA.cycles)
    (h₀ : a.val.val.1 = 0) (b : RealProjectiveCohomology) (hb : b ^ 2 = 0) :
    realProjectiveDGA.classMap a = b ↔
      (∫ z : ℂ, (formDensity a.val.val.2.2 false z).re) = realTotalPairing b := by
  rw [← realTotalPairing_actual_integral]
  constructor
  · exact fun h => congrArg realTotalPairing h
  · intro hi
    apply realProjectiveDualNumberEquiv.injective
    have he : (realProjectiveDualNumberEquiv b).fst ^ 2 = 0 := by
      rw [sq, ← TrivSqZeroExt.fst_mul, ← map_mul, ← sq, hb, map_zero]
      rfl
    apply TrivSqZeroExt.ext
    · rw [realProjectiveDualNumberEquiv_class, h₀, eq_zero_of_pow_eq_zero he]
      rfl
    · rw [realProjectiveDualNumberEquiv_integral, realProjectiveDualNumberEquiv_integral, hi]

/-- The generic marked stabilizer has order two. With that weight, matching
the single cusp coordinate integral forces the entire class comparison. -/
theorem oneHoled_class_iff_cusp_integral (a : realProjectiveDGA.cycles)
    (h₀ : a.val.val.1 = 0) :
    realProjectiveDGA.classMap a = (2 * Real.pi ^ 2) • markedShortCotangentClass ↔
      (∫ z : ℂ, (formDensity a.val.val.2.2 false z).re) / 2 =
        (∫⁻ x in {x : Fin 1 → ℝ | ∀ j, 0 < x j},
          ENNReal.ofReal (originalOneHoledHalfGap 0 (x 0)) *
            ∏ j : Fin 1, ENNReal.ofReal (x j)).toReal := by
  have hs : ((2 * Real.pi ^ 2) • markedShortCotangentClass) ^ 2 = 0 := by
    rw [smul_pow, actualMarkedCotangent_sq_zero, smul_zero]
  rw [projectiveClass_eq_iff_density a h₀ _ hs, map_smul,
    markedShortCotangentClass_ordinaryPairing, smul_eq_mul,
    original_one_holed_positive_coordinate_moment 0 le_rfl]
  constructor <;> intro h <;> linarith

end WP.External.TopPairing
