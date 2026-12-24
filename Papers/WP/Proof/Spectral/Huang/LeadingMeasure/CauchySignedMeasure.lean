import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.CauchyDensitySeries
import Papers.WP.Proof.Spectral.Huang.Bump.MovingMultiplier
import Papers.WP.Proof.Spectral.MultiplierProperties.RealFourier
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! The original leading signed measure, its support and strict variation bound. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.LeadingMeasure
open Set MeasureTheory WP.V5.Task2.CriticalMoving WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Spectral.MultiplierProperties
open scoped ENNReal NNReal

/-- The prior Cauchy series as one actual signed measure. -/
def leadingCauchyMeasure : SignedMeasure ℝ :=
  (1/2 : ℝ) • (Measure.dirac (0 : ℝ)).toSignedMeasure +
    (volume : Measure ℝ).withDensityᵥ leadingCauchyDensity

private theorem ofReal_half : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) := by
  simp only [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]

set_option maxHeartbeats 2000000 in
-- Computing variation uses the atom formula and the exact L¹ density identity.
/-- The endpoint atom and the summable density produce the strict variation bound. -/
theorem leading_cauchy_signed_measure_variation_lt : leadingCauchyMeasure.variation univ < 10 := by
  have hDensity : ((volume : Measure ℝ).withDensityᵥ leadingCauchyDensity).variation univ =
      ENNReal.ofReal ‖leadingCauchyDensity‖ := by
    rw [Measure.variation_withDensityᵥ (L1.integrable_coeFn leadingCauchyDensity),
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (L1.ofReal_norm_eq_lintegral leadingCauchyDensity).symm
  have hAtom : (((1/2 : ℝ) • (Measure.dirac (0 : ℝ)).toSignedMeasure).variation univ) = 1/2 := by
    rw [VectorMeasure.variation_smul, Measure.variation_toSignedMeasure]
    norm_num [Measure.smul_apply,Real.nnnorm_of_nonneg,ENNReal.coe_nnreal_eq,ofReal_half]
  calc
    _ ≤ (((1/2 : ℝ) • (Measure.dirac (0 : ℝ)).toSignedMeasure).variation +
      ((volume : Measure ℝ).withDensityᵥ leadingCauchyDensity).variation) univ :=
        VectorMeasure.variation_add_le univ
    _ = ENNReal.ofReal ‖leadingCauchyDensity‖ + 1/2 := by
      rw [Measure.add_apply,hAtom,hDensity,add_comm]
    _ = ENNReal.ofReal (‖leadingCauchyDensity‖ + 1/2) := by
      rw [ENNReal.ofReal_add (norm_nonneg _) (by norm_num)]
      rw [ofReal_half]
    _ < 10 := by
      rw [← ENNReal.ofReal_ofNat]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 leading_cauchy_density_variation_lt

/-- The unchanged real-axis multiplier, with its actual range encoded. -/
def leadingRealMultiplier (b : HuangBump) (r : ℝ) : Icc (0:ℝ) 1 :=
  ⟨((traceMovingMultiplier b).f r).re,
    (real_axis (traceMovingMultiplier b) r).2.1,
    (real_axis (traceMovingMultiplier b) r).2.2⟩

set_option maxHeartbeats 2000000 in
-- The multiplier follows from continuity of the compactly supported parameter integral.
theorem leading_real_multiplier_measurable (b : HuangBump) :
    Measurable (leadingRealMultiplier b) := by
  let b' := traceMovingMultiplier b
  have h : Continuous b'.f := by
    rw [← continuousOn_univ]
    apply continuousOn_integral_of_compact_support (k := Icc (-b'.L) b'.L) isCompact_Icc
    · have hc : Continuous b'.h := continuous_h b'
      exact (show Continuous (fun p : ℂ × ℝ => (b'.h p.2 : ℂ) *
          Complex.exp (-Complex.I*p.1*(p.2 : ℂ))) by fun_prop).continuousOn
    · intro z u _ hu
      have hz : b'.h u = 0 := by
        by_contra hn
        exact hu (b'.support_h hn)
      simp [hz]
  exact (Complex.continuous_re.comp (h.comp Complex.continuous_ofReal)).measurable.subtype_mk

/-- The literal compactly supported signed leading measure of J.6(iv). -/
def originalLeadingMu₀ (b : HuangBump) : SignedMeasure (Icc (0:ℝ) 1) :=
  (1/2 : ℝ) • leadingCauchyMeasure.map (leadingRealMultiplier b)

set_option maxHeartbeats 2000000 in
-- The bound transports variation through the measurable multiplier and scalar factor.
/-- The exact strict constant in J.6(iv) on the actual signed measure. -/
theorem original_leading_mu₀_variation_lt_five (b : HuangBump) :
    (originalLeadingMu₀ b).variation univ < 5 := by
  have hL : (leadingCauchyMeasure.map (leadingRealMultiplier b)).variation univ ≤
      leadingCauchyMeasure.variation univ := by
    refine (VectorMeasure.variation_map_le univ).trans_eq ?_
    exact (Measure.map_apply (leading_real_multiplier_measurable b) MeasurableSet.univ).trans
      (by rw [preimage_univ])
  unfold originalLeadingMu₀
  rw [VectorMeasure.variation_smul,Measure.smul_apply,Measure.nnreal_smul_coe_apply]
  have hHalf : ((‖(1/2 : ℝ)‖₊ : ℝ≥0∞)) = 1/2 := by norm_num [Real.nnnorm_of_nonneg]
  rw [hHalf]
  calc
    _ ≤ (1/2 : ℝ≥0∞) * leadingCauchyMeasure.variation univ := mul_le_mul_right hL _
    _ < (1/2 : ℝ≥0∞) * 10 := by
      have hh : (1/2 : ℝ≥0∞) ≠ 0 := by
        rw [← ofReal_half]
        exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      have hTop : (1/2 : ℝ≥0∞) ≠ ⊤ := by rw [← ofReal_half]; exact ENNReal.ofReal_ne_top
      gcongr
      exact leading_cauchy_signed_measure_variation_lt
    _ = _ := by
      rw [← ofReal_half, ← ENNReal.ofReal_ofNat (n := 10), ← ENNReal.ofReal_mul (by norm_num)]
      norm_num

end WP.V5.Spectral.LeadingMeasure
