import Papers.WP.Proof.Spectral.Huang.Bump.HuangBumpTests
import Papers.WP.Proof.Spectral.Huang.Mean.ExceptionalSpectralObjects
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.MultiplierWindow
open Set MeasureTheory Real Filter
open scoped Topology
open CriticalCountProof CriticalMeanProof

lemma multiplier_integrable (b : HuangBump) (ell : ℝ) :
    Integrable (fun u => huangBumpConvolution b u * cosh (sqrt (1/4-ell)*u)) := by
  apply Continuous.integrable_of_hasCompactSupport
    ((bump_convolution_continuous b).mul
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)))
  exact (bump_convolution_compact b).mul_right

lemma multiplier_continuous (b : HuangBump) : Continuous (exceptionalMultiplier b) := by
  have hc : Continuous (fun p : ℝ × ℝ =>
      huangBumpConvolution b p.2 * cosh (sqrt (1/4-p.1)*p.2)) :=
    ((bump_convolution_continuous b).comp continuous_snd).mul
      (Real.continuous_cosh.comp
        ((Real.continuous_sqrt.comp (continuous_const.sub continuous_fst)).mul continuous_snd))
  have h := continuousOn_integral_of_compact_support (μ := volume)
    (f := fun ell u : ℝ => huangBumpConvolution b u * cosh (sqrt (1/4-ell)*u))
    (s := (univ : Set ℝ)) (k := tsupport (huangBumpConvolution b))
    (bump_convolution_compact b).isCompact hc.continuousOn
    (fun _ u _ hu => by simp only [image_eq_zero_of_notMem_tsupport hu, zero_mul])
  exact continuousOn_univ.mp h

lemma multiplier_at_edge (b : HuangBump) : exceptionalMultiplier b (1/4) = 1 := by
  simp only [exceptionalMultiplier, sub_self, Real.sqrt_zero, zero_mul, Real.cosh_zero, mul_one]
  exact bump_convolution_integral_one b

lemma multiplier_range (b : HuangBump) (ell : ℝ) (hell : 0 < ell) :
    exceptionalMultiplier b ell ∈ Icc 0 (huangMultiplierA b) := by
  have hτ : sqrt (1/4-ell) ≤ (1/2 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have habs (u : ℝ) : |sqrt (1/4-ell)*u| ≤ |u/2| := by
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [abs_nonneg u]
  refine ⟨integral_nonneg (fun u => mul_nonneg (bump_convolution_nonneg b u) (cosh_pos _).le), ?_⟩
  exact integral_mono (multiplier_integrable b ell)
    (((bump_convolution_continuous b).mul
      (Real.continuous_cosh.comp (continuous_id.div_const 2))).integrable_of_hasCompactSupport
        (bump_convolution_compact b).mul_right)
    (fun u => mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (habs u))
      (bump_convolution_nonneg b u))

end WP.V5.Spectral.MultiplierWindow
