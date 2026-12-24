import Papers.WP.Proof.Geometry.ActualNeumannH1Extension.TraceParseval

/-! Full Fourier recovery for the SAME original period-one coefficients of
an arbitrary L2 trace. Continuity of the trace is not assumed. Mathlib's
already proved full Parseval theorem supplies all integer modes. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

namespace WP.V5.Stage1.FermiCollar

private theorem continuous_circle_memLp (f : ℝ → ℂ) (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
  exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    ((hf.norm.pow 2).intervalIntegrable 0 1).1

theorem actualCircleCoefficients_full_parseval_L2 (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    HasSum (fun k : ℤ => ‖actualCircleCoefficient f k‖ ^ 2)
      (∫ theta in (0 : ℝ)..1, ‖f theta‖ ^ 2) := by
  have h := hasSum_sq_fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) hf
  simpa only [← actualCircleCoefficient_eq_mathlib, sub_zero, inv_one, one_smul] using h

theorem actualCircleProjection_pairing_L2 (s : Finset ℤ) (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    (∫ theta in (0 : ℝ)..1, conj (actualCircleProjection s f theta) * f theta) =
      (∑ k ∈ s, (‖actualCircleCoefficient f k‖ ^ 2 : ℝ) : ℝ) := by
  have heq : (fun theta : ℝ => conj (actualCircleProjection s f theta) * f theta) =
      fun theta => ∑ k ∈ s, conj (actualCircleCoefficient f k) *
        (conj (circleMode k theta) * f theta) := by
    funext theta
    simp only [actualCircleProjection, map_sum, map_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [heq, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
    change (∑ k ∈ s, conj (actualCircleCoefficient f k) * actualCircleCoefficient f k) = _
    simp only [Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
  · intro k _
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    have hm := (continuous_circle_memLp (fun theta =>
      conj (actualCircleCoefficient f k) * conj (circleMode k theta))
        (continuous_const.mul
          (Complex.continuous_conj.comp (continuous_circleMode k)))).integrable_mul hf
    simpa only [IntegrableOn, Pi.mul_def, mul_assoc] using hm

theorem actualCircleProjection_residual_L2 (s : Finset ℤ) (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    (∫ theta in (0 : ℝ)..1, ‖f theta - actualCircleProjection s f theta‖ ^ 2) =
      (∫ theta in (0 : ℝ)..1, ‖f theta‖ ^ 2) -
        ∑ k ∈ s, ‖actualCircleCoefficient f k‖ ^ 2 := by
  let P := actualCircleProjection s f
  have hP : Continuous P := continuous_actualCircleProjection s f
  have hpoint (theta : ℝ) : ‖f theta - P theta‖ ^ 2 =
      ‖f theta‖ ^ 2 + ‖P theta‖ ^ 2 - 2 * (conj (P theta) * f theta).re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hiff : IntervalIntegrable (fun theta => ‖f theta‖ ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
  have hiP : IntervalIntegrable (fun theta => ‖P theta‖ ^ 2) volume 0 1 :=
    (hP.norm.pow 2).intervalIntegrable 0 1
  have hipair : IntervalIntegrable (fun theta => conj (P theta) * f theta) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((continuous_circle_memLp (fun theta => conj (P theta))
        (Complex.continuous_conj.comp hP)).integrable_mul hf)
  have hire : IntervalIntegrable (fun theta => (conj (P theta) * f theta).re) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hipair.1.re
  rw [show (fun theta => ‖f theta - P theta‖ ^ 2) =
      fun theta => ‖f theta‖ ^ 2 + ‖P theta‖ ^ 2 -
        2 * (conj (P theta) * f theta).re from funext hpoint,
    intervalIntegral.integral_sub (hiff.add hiP) (hire.const_mul _),
    intervalIntegral.integral_add hiff hiP, intervalIntegral.integral_const_mul]
  have hre := Complex.reCLM.intervalIntegral_comp_comm hipair
  change (∫ theta in (0 : ℝ)..1, (conj (P theta) * f theta).re) =
    (∫ theta in (0 : ℝ)..1, conj (P theta) * f theta).re at hre
  rw [hre]
  dsimp only [P]
  rw [actualCircleProjection_energy, actualCircleProjection_pairing_L2 s f hf]
  simp only [Complex.ofReal_re]
  ring

theorem actualCircleProjection_residual_tendsto_zero_L2 (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    Tendsto (fun s : Finset ℤ => ∫ theta in (0 : ℝ)..1,
      ‖f theta - actualCircleProjection s f theta‖ ^ 2) atTop (𝓝 0) := by
  have hs := actualCircleCoefficients_full_parseval_L2 f hf
  simp_rw [actualCircleProjection_residual_L2 _ f hf]
  have ht : Tendsto (fun s : Finset ℤ => ∑ k ∈ s, ‖actualCircleCoefficient f k‖ ^ 2)
      atTop (𝓝 (∫ theta in (0 : ℝ)..1, ‖f theta‖ ^ 2)) := hs
  have hc : Tendsto (fun _ : Finset ℤ => ∫ theta in (0 : ℝ)..1, ‖f theta‖ ^ 2)
      atTop (𝓝 (∫ theta in (0 : ℝ)..1, ‖f theta‖ ^ 2)) := tendsto_const_nhds
  simpa only [sub_self] using hc.sub ht

end WP.V5.Stage1.FermiCollar
