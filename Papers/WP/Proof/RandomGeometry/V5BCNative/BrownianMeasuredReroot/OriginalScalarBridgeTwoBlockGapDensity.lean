import Papers.WP.Proof.Probability.OriginalScalarBridgeTwoBlockMinimumDisintegration
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialRerootGapDensity

/-! The two actual ordinary bridge minima in their signed physical gap coordinates. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory WP.Probability.Wiener
open scoped NNReal ENNReal

namespace WP.V5.Brownian.MeasuredReroot

private def gapFactor (T : ℝ≥0) (x y u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (contourGapDensity T (x + y - 2 * u))

private theorem gapFactor_measurable (T : ℝ≥0) (x y : ℝ) :
    Measurable (gapFactor T x y) := by
  unfold gapFactor contourGapDensity
  have h : Measurable (fun u : ℝ => x + y - 2 * u) := by fun_prop
  exact ((measurable_const.mul h).div_const _ |>.mul
    ((measurable_gaussianPDFReal 0 T).comp h)).ennreal_ofReal

private theorem gapFactor_lt_top (T : ℝ≥0) (x y u : ℝ) : gapFactor T x y u < ∞ :=
  ENNReal.ofReal_lt_top

private theorem gaussianPDF_seam (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) (x y z : ℝ) :
    gaussianPDF x (s + t) y *
        gaussianPDF (ordinaryScalarBridgeSeamMean s t x y) (s * t / (s + t)) z =
      gaussianPDF x s z * gaussianPDF z t y := by
  unfold gaussianPDF
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    originalScalarBridge_seam_gaussianDensity s t hs ht x y z]

/-- The original endpoint transition times the joint law of the physical seam and
both actual ordinary bridge minima factors exactly into the two contour gap densities. -/
theorem ordinaryScalarBridgeTwoBlockMinimum_gap_lintegral
    (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) (x y : ℝ)
    (f : ℝ × ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    gaussianPDF x (s + t) y *
      (∫⁻ q, f q ∂(ordinaryScalarBridgeMeasure (s + t) x y).map
        (ordinaryScalarBridgeTwoBlockMinimum s t)) =
    ∫⁻ z, ∫⁻ u in Iio (min x z), ∫⁻ v in Iio (min z y),
      gapFactor s x z u * (gapFactor t z y v * f (z, u, v)) := by
  let k := s * t / (s + t)
  let m := ordinaryScalarBridgeSeamMean s t x y
  have hk : 0 < k := by dsimp only [k]; positivity
  have hG (q : ℝ) (T : ℝ≥0) (r : ℝ) : gaussianPDF q T r ≠ ∞ := ENNReal.ofReal_ne_top
  have hGm : Measurable (gaussianPDF m k) := measurable_gaussianPDF m k
  rw [ordinaryScalarBridgeTwoBlockMinimum_lintegral s t hs ht x y f hf]
  change gaussianPDF x (s + t) y * (∫⁻ z, _ ∂gaussianReal m k) = _
  rw [gaussianReal_of_var_ne_zero m hk.ne',
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hGm
      (Filter.Eventually.of_forall fun z => lt_top_iff_ne_top.2 (hG m k z)) _,
    ← lintegral_const_mul' _ _ (hG x (s + t) y)]
  apply lintegral_congr
  intro z
  let L := (ordinaryScalarBridgeMeasure s x z).map (compactWienerMinimum s)
  let R := (ordinaryScalarBridgeMeasure t z y).map (compactWienerMinimum t)
  change gaussianPDF x (s + t) y *
      (gaussianPDF m k z * (lintegral L (fun u => lintegral R (fun v => f (z, u, v))))) = _
  rw [← mul_assoc, gaussianPDF_seam s t hs ht x y z,
    mul_assoc, ← lintegral_const_mul' (gaussianPDF z t y) _ (hG z t y)]
  have hRight : ∀ u : ℝ, gaussianPDF z t y * (lintegral R (fun v => f (z, u, v))) =
      ∫⁻ v in Iio (min z y), gapFactor t z y v * f (z, u, v) := by
    intro u
    rw [← smul_eq_mul, ← lintegral_smul_measure]
    have hLaw : gaussianPDF z t y • R =
        (volume.restrict (Iio (min z y))).withDensity (gapFactor t z y) :=
      ordinaryScalarBridgeMinimum_gaussianGapDensity t ht z y
    rw [hLaw, lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (gapFactor_measurable t z y) (Filter.Eventually.of_forall (gapFactor_lt_top t z y))]
    rfl
  simp_rw [hRight]
  rw [← smul_eq_mul, ← lintegral_smul_measure]
  have hLaw : gaussianPDF x s z • L =
      (volume.restrict (Iio (min x z))).withDensity (gapFactor s x z) :=
    ordinaryScalarBridgeMinimum_gaussianGapDensity s hs x z
  rw [hLaw, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (gapFactor_measurable s x z) (Filter.Eventually.of_forall (gapFactor_lt_top s x z))]
  apply lintegral_congr
  intro u
  exact (lintegral_const_mul' _ _ (gapFactor_lt_top s x z u).ne).symm

end WP.V5.Brownian.MeasuredReroot
