import Papers.WP.Proof.Probability.V5SpineClassicalProposal.MarkovTargets
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! A stationary Markov kernel acts contractively on real L². -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WP.Probability.SpineClassical

variable {E : Type*} [MeasurableSpace E]
  {ν : Measure E} {R : Kernel E E} [IsMarkovKernel R]

/-- Jensen's inequality integrated against the invariant first marginal. -/
theorem stationary_kernel_eLpNorm_le (hR : R.Invariant ν) {f : E → ℝ}
    (hf : StronglyMeasurable f) :
    eLpNorm (fun x => ∫ y, f y ∂R x) 2 ν ≤ eLpNorm f 2 ν := by
  have hMean : StronglyMeasurable (fun x => ∫ y, f y ∂R x) :=
    hf.integral_kernel
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top hMean.aestronglyMeasurable, ENNReal.toReal_ofNat]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂R x ∂ν := by
      apply lintegral_mono
      intro x
      have hOne : ‖∫ y, f y ∂R x‖ₑ ≤ eLpNorm f 1 (R x) := by
        rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
        exact enorm_integral_le_lintegral_enorm f
      have hTwo : ‖∫ y, f y ∂R x‖ₑ ≤ eLpNorm f 2 (R x) :=
        hOne.trans (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
      have hSquare := ENNReal.rpow_le_rpow hTwo (show 0 ≤ (2 : ℝ) by norm_num)
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
        hf.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul] at hSquare
      simpa using hSquare
    _ = ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂(R ∘ₘ ν) :=
      by
      simpa only [ENNReal.rpow_two] using
        (Measure.lintegral_bind (Kernel.aemeasurable R)
          (hf.enorm.pow_const (2 : ℕ)).aemeasurable).symm
    _ = _ := by rw [hR]

private theorem stationaryKernelL2_memLp (hR : R.Invariant ν) (f : Lp ℝ 2 ν) :
    MemLp (fun x => ∫ y, f y ∂R x) 2 ν :=
  (stationary_kernel_eLpNorm_le hR (Lp.stronglyMeasurable f)).trans_lt (Lp.memLp f)

/-- The L² class of the measurable row integral. -/
def stationaryKernelL2 (hR : R.Invariant ν) (f : Lp ℝ 2 ν) : Lp ℝ 2 ν :=
  (stationaryKernelL2_memLp hR f).toLp _

theorem stationaryKernelL2_ae_eq (hR : R.Invariant ν) (f : Lp ℝ 2 ν) :
    ⇑(stationaryKernelL2 hR f) =ᵐ[ν] fun x => ∫ y, f y ∂R x :=
  MemLp.coeFn_toLp _

theorem stationaryKernelL2_norm_le (hR : R.Invariant ν) (f : Lp ℝ 2 ν) :
    ‖stationaryKernelL2 hR f‖ ≤ ‖f‖ := by
  rw [stationaryKernelL2, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
    (stationary_kernel_eLpNorm_le hR (Lp.stronglyMeasurable f))

variable [IsProbabilityMeasure ν]

theorem stationaryKernelL2_sub (hR : R.Invariant ν) (f g : Lp ℝ 2 ν) :
    stationaryKernelL2 hR (f - g) = stationaryKernelL2 hR f - stationaryKernelL2 hR g := by
  have hRows (u : Lp ℝ 2 ν) : ∀ᵐ x ∂ν, Integrable u (R x) := by
    have hInt : Integrable u (R ∘ₘ ν) := by
      rw [hR]
      exact (Lp.memLp u).integrable (by norm_num)
    exact Measure.ae_integrable_of_integrable_comp hInt
  have hSub : ∀ᵐ x ∂ν, ⇑(f - g) =ᵐ[R x] f - g := by
    apply Measure.ae_ae_of_ae_comp
    rw [hR]
    exact Lp.coeFn_sub f g
  apply Lp.ext
  filter_upwards [stationaryKernelL2_ae_eq hR (f - g),
    stationaryKernelL2_ae_eq hR f, stationaryKernelL2_ae_eq hR g,
    Lp.coeFn_sub (stationaryKernelL2 hR f) (stationaryKernelL2 hR g),
    hRows f, hRows g, hSub] with x hfg hf hg hd hIf hIg hPoint
  rw [hfg, hd, integral_congr_ae hPoint]
  simp only [Pi.sub_apply, hf, hg, integral_sub hIf hIg]

theorem stationaryKernelL2_zero (hR : R.Invariant ν) :
    stationaryKernelL2 hR 0 = 0 := by
  simpa using stationaryKernelL2_sub hR (0 : Lp ℝ 2 ν) 0

end WP.Probability.SpineClassical
