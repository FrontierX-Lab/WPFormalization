import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryOffspringVarianceBessel
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalContourWeakLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualBlackKestenCutCount
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourCodingScale

/-! Evaluate the true original half-type lifetime scale and rewrite its
proved normalized weak limit in the original Budd–Curien normalization. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open WP Common SourceTail CoefficientRoot WP.V5.Brownian.MeasuredReroot
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.BC.Geometry

private theorem arityScale_sq_eq_integral :
    arityScale^2 = ∫ z : ℤ, (z : ℝ)^2 ∂actualBCOffspringIncrement := by
  rw [arityScale, Real.sq_sqrt
    (actualBCMarkedProjectionVariance_pos (1, 0) (Or.inl one_ne_zero)).le]
  unfold actualBCMarkedProjectionVariance
  rw [← actualBCMarkedOffspring_map_increment, integral_map
    (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  simp [actualBCMarkedCenteredProjection, actualBCMarkedOffspringStep]

/-- The original angular physical lifetime multiplier is exactly the
published height scale, with the original conditioned red leaf count. -/
theorem originalOrdinaryPhysicalArityScale_mul_arityScale_eq_published :
    originalOrdinaryPhysicalArityScale * arityScale = originalBCContourHeightScale := by
  obtain ⟨S⟩ := sourceFamily_nonempty
  have hJ₀ : 0 < J0 (firstJ₀Zero / 2) := by
    have hArg : (Real.pi / 2) ∈ Ico 0 Real.pi :=
      ⟨(half_pos Real.pi_pos).le, half_lt_self Real.pi_pos⟩
    have hh := criticalH_native_pos _ hArg
    simpa [H, show firstJ₀Zero * (Real.pi / 2) / Real.pi = firstJ₀Zero / 2 by field_simp]
      using hh
  have hJ₁ : 0 < J1 firstJ₀Zero :=
    AnalyticClosure.actual_J1_pos_to_firstZero _ ⟨firstJ0Zero_pos, le_rfl⟩
  have hJ₁h : 0 < J1 (firstJ₀Zero / 2) :=
    AnalyticClosure.actual_J1_pos_to_firstZero _ ⟨half_pos firstJ0Zero_pos,
      (half_lt_self firstJ0Zero_pos).le⟩
  have hRed : 0 < actualBCMarkedRedMean := by
    rw [actualBCMarkedRedMean_eq_bessel]
    exact div_pos hJ₁ (mul_pos (mul_pos (by norm_num) hJ₁h) hJ₀)
  have hAr : 0 < arityScale := Real.sqrt_pos.mpr
    (actualBCMarkedProjectionVariance_pos (1, 0) (Or.inl one_ne_zero))
  have hSquare : (arityScale * Real.sqrt actualBCMarkedRedMean)^2 =
      (J1 firstJ₀Zero / (J0 (firstJ₀Zero / 2))^2)^2 := by
    rw [mul_pow, Real.sq_sqrt hRed.le, arityScale_sq_eq_integral,
      actualBCOffspringIncrement_second_moment_eq_bessel, actualBCMarkedRedMean_eq_bessel]
    field_simp [hJ₀.ne', hJ₁.ne', hJ₁h.ne']
  have hProduct := (sq_eq_sq₀ (mul_nonneg hAr.le (Real.sqrt_nonneg _))
    (div_nonneg hJ₁.le (sq_nonneg _))).mp hSquare
  have hRight : actualOrdinaryRightSiblingMean = arityScale^2 / 2 := by
    linarith [actualOrdinaryRightSiblingMean_eq_arityScale]
  calc
    originalOrdinaryPhysicalArityScale * arityScale =
        2 * actualBlackMutantPhysicalLengthMean /
          (arityScale * Real.sqrt actualBCMarkedRedMean) := by
      change ((actualBlackMutantPhysicalLengthMean / actualOrdinaryRightSiblingMean) /
        Real.sqrt actualBCMarkedRedMean) * arityScale = _
      rw [hRight]
      field_simp [hAr.ne', (Real.sqrt_pos.mpr hRed).ne']
    _ = originalBCContourHeightScale := by
      rw [hProduct, actualBlackMutantPhysicalLengthMean_eq_bessel S, originalBCContourHeightScale]
      field_simp [hJ₀.ne', hJ₁.ne']

private abbrev Path := C(I, ℝ)

/-- The original radial excursion law on the unit physical clock with
its published lifetime scaling. -/
def originalHalfTypePublishedPhysicalContourExcursionProbability : ProbabilityMeasure Path :=
  normalizedExcursionRadialBridgeLaw.map
    (fun e => originalBCContourHeightScale • originalNormalizedRadialUnitPath e)

/-- Equality of the exact original half-type lifetime laws at the
arity normalization and at the published normalization. -/
theorem originalHalfTypePhysicalContourExcursionProbability_eq_published :
    originalHalfTypePhysicalContourExcursionProbability =
      originalHalfTypePublishedPhysicalContourExcursionProbability := by
  apply ProbabilityMeasure.toMeasure_injective
  have hMap : Measurable (fun f : Path => originalOrdinaryPhysicalArityScale • f) := by fun_prop
  have hSMul : Measurable (fun f : Path => arityScale • f) := by fun_prop
  have hArity : Measurable (fun e : C(ℝ, ℝ) => arityScale • originalNormalizedRadialUnitPath e) :=
    hSMul.comp measurable_originalNormalizedRadialUnitPath
  simp only [originalHalfTypePhysicalContourExcursionProbability,
    originalHalfTypePublishedPhysicalContourExcursionProbability,
    actualArityRadialExcursionProbability,
    ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hMap hArity]
  congr 1
  funext e
  simp only [Function.comp_apply, smul_smul,
    originalOrdinaryPhysicalArityScale_mul_arityScale_eq_published]

/-- The true original half-type fixed-leaf physical contour height has the
published Bessel-scaled lifetime weak limit on the physical unit clock. -/
theorem originalHalfTypePhysicalContourHeight_published_weak_limit :
    Tendsto (fun n : ℕ =>
      (originalHalfTypeFixedLeafProbability n).map finiteNormalizedContourHeight)
      atTop (𝓝 originalHalfTypePublishedPhysicalContourExcursionProbability) := by
  rw [← originalHalfTypePhysicalContourExcursionProbability_eq_published]
  exact originalHalfTypePhysicalContourHeight_weak_limit
    originalHalfTypePublishedPhysicalContourExcursionProbability

end WP.V5.Brownian.BC.OrdinaryOffspring
