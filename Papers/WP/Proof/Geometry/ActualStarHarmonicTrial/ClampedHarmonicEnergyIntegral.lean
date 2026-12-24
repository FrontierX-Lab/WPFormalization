import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ClampedHarmonicEnergy

/-! Exact full extended-cylinder weak energy. Both tails of the constructed
profile have zero derivative. All angular modes use the actual period-one
Lebesgue cell; there is no truncation or omitted interface contribution. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets

theorem modeCellMeasure_radial_lintegral (lo hi : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f p.1 ∂modeCellMeasure lo hi) = ∫⁻ r in Ioo lo hi, f r := by
  change (∫⁻ p, f p.1 ∂(volume.prod volume).restrict (Ioo lo hi ×ˢ Icc (0 : ℝ) 1)) = _
  rw [← Measure.prod_restrict]
  have hprod := lintegral_prod (μ := volume.restrict (Ioo lo hi))
    (ν := volume.restrict (Icc (0 : ℝ) 1)) (fun p : ℝ × ℝ => f p.1)
    (hf.comp measurable_fst).aemeasurable
  simpa only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, mul_one] using hprod

theorem clamped_harmonic_physical_energy_exact (ell R : ℝ) (hell : 0 < ell)
    (hR : 0 < R) (p q : ℂ) :
    (∫⁻ x, ENNReal.ofReal (cylinderWeakPhysicalDensity ell
      (clampedComplexHarmonicDX R p q) (clampedComplexHarmonicDY R p q) x)
        ∂modeCellMeasure (-R - 1) (R + 1)) =
      ENNReal.ofReal (conductance ell R * ‖q - p‖ ^ 2) := by
  let F : ℝ → ℝ := fun r => ell * Real.cosh r * ‖deriv (complexHarmonicRadial R p q) r‖ ^ 2
  have hF : Continuous F := (continuous_const.mul Real.continuous_cosh).mul
    ((contDiff_complexHarmonicRadial R p q).continuous_deriv_one.norm.pow 2)
  have hnn (r : ℝ) : 0 ≤ F r := mul_nonneg
    (mul_pos hell (Real.cosh_pos r)).le (sq_nonneg _)
  have hfi : IntegrableOn F (Ioc (-R) R) volume :=
    hF.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hp (x : Plane) : ENNReal.ofReal (cylinderWeakPhysicalDensity ell
      (clampedComplexHarmonicDX R p q) (clampedComplexHarmonicDY R p q) x) =
      ((Ioc (-R) R).indicator (fun r => ENNReal.ofReal (F r))) x.1 := by
    rw [clampedComplexHarmonic_density]
    by_cases hx : x.1 ∈ Ioc (-R) R
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero]
  have hbound : Ioc (-R) R ⊆ Ioo (-R - 1) (R + 1) := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  calc
    _ = ∫⁻ x, ((Ioc (-R) R).indicator (fun r => ENNReal.ofReal (F r))) x.1
        ∂modeCellMeasure (-R - 1) (R + 1) := lintegral_congr hp
    _ = ∫⁻ r in Ioo (-R - 1) (R + 1),
        (Ioc (-R) R).indicator (fun r => ENNReal.ofReal (F r)) r :=
      modeCellMeasure_radial_lintegral _ _ _
        (hF.measurable.ennreal_ofReal.indicator measurableSet_Ioc)
    _ = ∫⁻ r in Ioc (-R) R, ENNReal.ofReal (F r) := by
      rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr hbound]
    _ = ENNReal.ofReal (∫ r in Ioc (-R) R, F r) :=
      (ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hnn)).symm
    _ = ENNReal.ofReal (conductance ell R * ‖q - p‖ ^ 2) := by
      rw [← intervalIntegral.integral_of_le (neg_le_self hR.le)]
      exact congrArg ENNReal.ofReal (complexHarmonicRadial_energy ell R p q hR)

end WP.V5.Stage1.FermiCollar
