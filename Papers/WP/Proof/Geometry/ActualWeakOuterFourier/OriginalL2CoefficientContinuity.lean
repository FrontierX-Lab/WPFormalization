import Papers.WP.Proof.Geometry.ActualWeakOuterFourier.OriginalL2TraceRecovery
import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.CylinderH1TraceBound

/-! The actual coefficient of the original L2 trace is continuous for the
same L2 trace convergence. This is an OWN consumer of complete Parseval,
not an additional trace or Fourier admissibility field. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ENNReal

namespace WP.V5.Stage1.FermiCollar

theorem original_coefficient_interval_integrable (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1))) (k : ℤ) :
    IntervalIntegrable (fun theta => conj (circleMode k theta) * f theta) volume 0 1 := by
  have hcont : Continuous (fun theta : ℝ => conj (circleMode k theta)) :=
    Complex.continuous_conj.comp (continuous_circleMode k)
  have hm : MemLp (fun theta => conj (circleMode k theta)) 2
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
      ((hcont.norm.pow 2).intervalIntegrable 0 1).1
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (hm.integrable_mul hf)

theorem actualCircleCoefficient_sub_L2 (f g : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) 1))) (k : ℤ) :
    actualCircleCoefficient (f - g) k =
      actualCircleCoefficient f k - actualCircleCoefficient g k := by
  unfold actualCircleCoefficient
  simp only [Pi.sub_apply, mul_sub]
  exact intervalIntegral.integral_sub
    (original_coefficient_interval_integrable f hf k)
    (original_coefficient_interval_integrable g hg k)

theorem actualCircleCoefficient_L2_lipschitz (f g : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) 1))) (k : ℤ) :
    ‖actualCircleCoefficient f k - actualCircleCoefficient g k‖ ≤
      lpNorm (f - g) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
  have hnonneg : 0 ≤ ∫ theta in (0 : ℝ)..1,
      ‖(f - g) theta - actualCircleProjection {k} (f - g) theta‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  rw [actualCircleProjection_residual_L2 _ (f - g) (hf.sub hg)] at hnonneg
  simp only [Finset.sum_singleton, actualCircleCoefficient_sub_L2 f g hf hg] at hnonneg
  have hsq := L2_lpNorm_square_integral (volume.restrict (Ioc (0 : ℝ) 1))
    (f - g) (hf.sub hg)
  rw [← intervalIntegral.integral_of_le zero_le_one] at hsq
  have hlp : 0 ≤ lpNorm (f - g) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := lpNorm_nonneg
  nlinarith [norm_nonneg (actualCircleCoefficient f k - actualCircleCoefficient g k)]

theorem actualCircleCoefficient_tendsto_of_L2_trace (seq : ℕ → ℝ → ℂ) (f : ℝ → ℂ)
    (hs : ∀ n, MemLp (seq n) 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (hc : Tendsto (fun n => eLpNorm (seq n - f) 2
      (volume.restrict (Icc (0 : ℝ) 1))) atTop (𝓝 0)) (k : ℤ) :
    Tendsto (fun n => actualCircleCoefficient (seq n) k) atTop
      (𝓝 (actualCircleCoefficient f k)) := by
  rw [← restrict_Ioc_eq_restrict_Icc] at hc
  have hnorm := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hc
  simp only [ENNReal.toReal_zero] at hnorm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    actualCircleCoefficient_L2_lipschitz (seq n) f (hs n) hf k) hnorm

end WP.V5.Stage1.FermiCollar
