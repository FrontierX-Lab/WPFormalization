import Papers.WP.Proof.Probability.OriginalPositiveBridgeMinimum

/-! A physical gap of the original excursion contributes a Gaussian
density evaluated at the contour tree distance between its endpoints. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace WP.V5.Brownian.MeasuredReroot

open WP.Probability.Wiener

/-- The gap density written as a function of the original tree distance. -/
def contourGapDensity (T : ℝ≥0) (d : ℝ) : ℝ :=
  (2 * d / (T : ℝ)) * gaussianPDFReal 0 T d

private theorem gaussianPDFReal_mul_bridgeMinimum (T : ℝ≥0) (hT : 0 < T)
    (x y m : ℝ) :
    gaussianPDFReal x T y * positiveBridgeMinimumAntiderivative T x y m =
      gaussianPDFReal 0 T (x + y - 2 * m) := by
  unfold gaussianPDFReal positiveBridgeMinimumAntiderivative
  rw [sub_zero, mul_assoc, ← Real.exp_add]
  have ht : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hArg : -(y - x) ^ 2 / (2 * (T : ℝ)) +
      -2 * (x - m) * (y - m) / (T : ℝ) = -(x + y - 2 * m) ^ 2 / (2 * (T : ℝ)) := by
    field_simp [ht]
    ring
  rw [hArg]

private theorem gaussianPDFReal_neg_left (T : ℝ≥0) (x y : ℝ) :
    gaussianPDFReal (-x) T y = gaussianPDFReal 0 T (x + y) := by
  unfold gaussianPDFReal
  rw [sub_zero, sub_neg_eq_add, add_comm x y]

private theorem bridgeMinimumNormalizer_pos (T : ℝ≥0) (hT : 0 < T) (x y : ℝ)
    (hx : 0 < x) (hy : 0 < y) :
    0 < 1 - positiveBridgeMinimumAntiderivative T x y 0 := by
  apply sub_pos.mpr
  unfold positiveBridgeMinimumAntiderivative
  rw [sub_zero, sub_zero, Real.exp_lt_one_iff]
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  exact div_neg_of_neg_of_pos (by nlinarith only [mul_pos hx hy]) ht

private theorem killedGapWeight_eq (T : ℝ≥0) (hT : 0 < T) (x y : ℝ) :
    gaussianPDF x T y - gaussianPDF (-x) T y =
      ENNReal.ofReal (gaussianPDFReal x T y) *
        ENNReal.ofReal (1 - positiveBridgeMinimumAntiderivative T x y 0) := by
  unfold gaussianPDF
  rw [← ENNReal.ofReal_sub _ (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    gaussianPDFReal_neg_left T x y]
  have h := gaussianPDFReal_mul_bridgeMinimum T hT x y 0
  rw [mul_zero, sub_zero] at h
  rw [← h, mul_sub, mul_one]

/-- The transition weight from the original killed Brownian heat kernel
times the actual minimum law depends only on the endpoint tree distance
with Gaussian variance T and the physical coefficient 2. -/
theorem originalPositiveBridgeKernel_minimum_killedGapDensity (T : ℝ≥0) (hT : 0 < T)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (gaussianPDF x T y - gaussianPDF (-x) T y) •
        (originalPositiveBridgeKernel T (x, y)).map (compactWienerMinimum T) =
      (volume.restrict (Ioo 0 (min x y))).withDensity
        (fun m => ENNReal.ofReal (contourGapDensity T (x + y - 2 * m))) := by
  let M := volume.restrict (Ioo (0 : ℝ) (min x y))
  let c := ENNReal.ofReal (1 - positiveBridgeMinimumAntiderivative T x y 0)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (bridgeMinimumNormalizer_pos T hT x y hx hy)).ne'
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  rw [originalPositiveBridgeKernel_minimum_law T hT x y hx hy,
    killedGapWeight_eq T hT x y]
  change (ENNReal.ofReal (gaussianPDFReal x T y) * c) •
      c⁻¹ • M.withDensity (fun m => ENNReal.ofReal (positiveBridgeMinimumRawDensity T x y m)) = _
  rw [smul_smul, mul_assoc, ENNReal.mul_inv_cancel hc hct, mul_one]
  ext A hA
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hA, withDensity_apply _ hA,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro m
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  unfold positiveBridgeMinimumRawDensity contourGapDensity
  rw [← gaussianPDFReal_mul_bridgeMinimum T hT x y m]
  ring

/-- Integrate the original positive bridge minimum with its actual
killed transition factor as a Lebesgue integral in the gap minimum. -/
theorem originalPositiveBridgeKernel_minimum_killedGap_lintegral (T : ℝ≥0) (hT : 0 < T)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (gaussianPDF x T y - gaussianPDF (-x) T y) *
        (∫⁻ m, F (compactWienerMinimum T m) ∂originalPositiveBridgeKernel T (x, y)) =
      ∫⁻ m in Ioo 0 (min x y), ENNReal.ofReal (contourGapDensity T (x + y - 2 * m)) * F m := by
  have hd : Measurable (fun m : ℝ => ENNReal.ofReal (contourGapDensity T (x + y - 2 * m))) := by
    unfold contourGapDensity gaussianPDFReal
    fun_prop
  change (gaussianPDF x T y - gaussianPDF (-x) T y) •
    (∫⁻ m, F (compactWienerMinimum T m) ∂originalPositiveBridgeKernel T (x, y)) = _
  rw [← lintegral_map hF (measurable_compactWienerMinimum T), ← lintegral_smul_measure,
    originalPositiveBridgeKernel_minimum_killedGapDensity T hT x y hx hy,
    lintegral_withDensity_eq_lintegral_mul _ hd hF]
  rfl

/-- The endpoint transition multiplied by the actual ordinary bridge minimum law has
the same physical gap density below both endpoints, without imposing a barrier. -/
theorem ordinaryScalarBridgeMinimum_gaussianGapDensity (T : ℝ≥0) (hT : 0 < T) (x y : ℝ) :
    gaussianPDF x T y • (ordinaryScalarBridgeMeasure T x y).map (compactWienerMinimum T) =
      (volume.restrict (Iio (min x y))).withDensity
        (fun m => ENNReal.ofReal (contourGapDensity T (x + y - 2 * m))) := by
  rw [ordinaryScalarBridgeMinimum_law T hT x y]
  ext S hS
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hS, withDensity_apply _ hS,
    ← lintegral_const_mul' _ _ (show gaussianPDF x T y ≠ ∞ from ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro m
  unfold gaussianPDF
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  unfold positiveBridgeMinimumRawDensity contourGapDensity
  rw [← gaussianPDFReal_mul_bridgeMinimum T hT x y m]
  ring

end WP.V5.Brownian.MeasuredReroot
