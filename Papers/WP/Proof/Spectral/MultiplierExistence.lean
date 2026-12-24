import Papers.WP.Proof.Spectral.HuangMultiplierDefinitions
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped Convolution
namespace WP.V5.Spectral.MultiplierExistence
open WP.V5.Task2.CriticalMoving


private theorem selfConvolution_eq (b : ℝ → ℝ) :
    selfConvolution b = b ⋆[lsmul ℝ ℝ, volume] b := by
  ext x
  simp only [selfConvolution, convolution_def, lsmul_apply, smul_eq_mul]

theorem multiplier_h_smooth (b : HuangMultiplier) :
    ContDiff ℝ (⊤ : ℕ∞) b.h := by
  rw [HuangMultiplier.h, selfConvolution_eq]
  exact b.compactSupport.contDiff_convolution_left (lsmul ℝ ℝ) b.smooth
    b.smooth.continuous.locallyIntegrable

theorem multiplier_h_compact (b : HuangMultiplier) : HasCompactSupport b.h := by
  rw [HuangMultiplier.h, selfConvolution_eq]
  exact b.compactSupport.convolution (lsmul ℝ ℝ) b.compactSupport

theorem multiplier_h_nonneg (b : HuangMultiplier) (u : ℝ) : 0 ≤ b.h u :=
  integral_nonneg fun v => mul_nonneg (b.nonneg v) (b.nonneg (u - v))

theorem multiplier_h_even (b : HuangMultiplier) : Function.Even b.h := by
  rw [HuangMultiplier.h, selfConvolution_eq]
  intro x
  exact convolution_neg_of_neg_eq (μ := volume) (lsmul ℝ ℝ)
    (Filter.Eventually.of_forall b.even) (Filter.Eventually.of_forall b.even)

theorem huang_multiplier_nonempty : Nonempty HuangMultiplier := by
  let bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let b : ℝ → ℝ := bump.normed volume
  have hi : Integrable b := bump.integrable_normed
  have hm : ∫ x, b x = 1 := bump.integral_normed
  have hconv : selfConvolution b = b ⋆[lsmul ℝ ℝ, volume] b := by
    ext x
    simp only [selfConvolution, convolution_def, lsmul_apply, smul_eq_mul]
  refine ⟨{ b₀ := b
            smooth := bump.contDiff_normed
            compactSupport := bump.hasCompactSupport_normed
            even := fun x => bump.normed_neg x
            nonneg := bump.nonneg_normed
            L := 4
            L_pos := by norm_num
            support_h := ?_
            integral_h := ?_ }⟩
  · rw [hconv]
    intro u hu
    rcases support_convolution_subset (lsmul ℝ ℝ) hu with ⟨x, hx, y, hy, rfl⟩
    have hx' : |x| < 2 := by
      simpa [b, bump.support_normed_eq, Real.dist_eq, bump] using hx
    have hy' : |y| < 2 := by
      simpa [b, bump.support_normed_eq, Real.dist_eq, bump] using hy
    exact ⟨by linarith [neg_abs_le x, neg_abs_le y], by linarith [le_abs_self x, le_abs_self y]⟩
  · rw [hconv, integral_convolution (lsmul ℝ ℝ) hi hi, hm]
    norm_num
end WP.V5.Spectral.MultiplierExistence
