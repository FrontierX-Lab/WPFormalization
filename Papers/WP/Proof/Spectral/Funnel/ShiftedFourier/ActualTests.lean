import Papers.WP.Proof.Spectral.Funnel.ShiftedFourier.Convolution
import Papers.WP.Proof.Spectral.Huang.Bump.HuangBumpTests
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Actual ALL positive convolution powers, never a fake Dirac at j=0. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ShiftedFourier
open MeasureTheory Set Complex CriticalCountProof
open scoped Convolution

lemma real_convolution_smooth {h g : ℝ → ℝ}
    (hhc : HasCompactSupport h) (hhd : ContDiff ℝ (⊤ : ℕ∞) h)
    (hg : Continuous g) : ContDiff ℝ (⊤ : ℕ∞) (realConvolution h g) := by
  rw [realConvolution_eq]
  exact hhc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hhd hg.locallyIntegrable

lemma positive_power_smooth_compact (h : ℝ → ℝ)
    (hhc : HasCompactSupport h) (hhd : ContDiff ℝ (⊤ : ℕ∞) h) (n : ℕ) :
    HasCompactSupport (huangPositiveConvolutionPower h n) ∧
      ContDiff ℝ (⊤ : ℕ∞) (huangPositiveConvolutionPower h n) := by
  induction n with
  | zero => exact ⟨hhc, hhd⟩
  | succ n ih =>
    change HasCompactSupport (realConvolution h (huangPositiveConvolutionPower h n)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (realConvolution h (huangPositiveConvolutionPower h n))
    exact ⟨realConvolution_compact hhc ih.1, real_convolution_smooth hhc hhd ih.2.continuous⟩

lemma actual_convolution_test_smooth_compact (b : HuangBump) (j : ℕ) (hj : 1 ≤ j) :
    HasCompactSupport (huangConvolutionTest b j) ∧
      ContDiff ℝ (⊤ : ℕ∞) (huangConvolutionTest b j) := by
  have hh : ContDiff ℝ (⊤ : ℕ∞) (huangBumpConvolution b) :=
    real_convolution_smooth b.compact_support b.smooth b.smooth.continuous
  have h := positive_power_smooth_compact (huangBumpConvolution b) (bump_convolution_compact b) hh (j-1)
  simpa only [huangConvolutionTest, ite_eq_right (by omega : j ≠ 0)] using h

/-- EVERY original positive convolution test has genuine shifted inversion,
with the full physical Fourier normalization and all real shifts/endpoints. -/
theorem actual_test_shifted_inversion (b : HuangBump) (j : ℕ) (hj : 1 ≤ j) (tau u : ℝ) :
    Integrable (fun r : ℝ => unscaledTransform (fun v => (huangConvolutionTest b j v : ℂ))
      ((r : ℂ) + Complex.I * (tau : ℂ))) ∧
      (huangConvolutionTest b j u : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ r : ℝ, unscaledTransform (fun v => (huangConvolutionTest b j v : ℂ))
          ((r : ℂ) + Complex.I * (tau : ℂ)) *
            Complex.exp (Complex.I * (r : ℂ) * (u : ℂ) - (tau : ℂ) * (u : ℂ))) := by
  obtain ⟨hc, hd⟩ := actual_convolution_test_smooth_compact b j hj
  exact smooth_compact_shifted_inversion _ (hc.comp_left (by simp))
    (Complex.ofRealCLM.contDiff.comp hd) tau u

/-- Literal scalar Fourier transform of the ORIGINAL bump convolution. -/
def bumpTransform (b : HuangBump) (r : ℂ) : ℂ :=
  unscaledTransform (fun v => (huangBumpConvolution b v : ℂ)) r

/-- Original source F(z)=f(i(z-1/2)), not a free analytic function. -/
def sourceMultiplierF (b : HuangBump) (z : ℂ) : ℂ :=
  bumpTransform b (Complex.I * (z - 1 / 2))

lemma actual_test_transform (b : HuangBump) (j : ℕ) (hj : 1 ≤ j) (r : ℂ) :
    unscaledTransform (fun v => (huangConvolutionTest b j v : ℂ)) r = bumpTransform b r ^ j := by
  have h := positive_power_transform (huangBumpConvolution b) (bump_convolution_continuous b)
    (bump_convolution_compact b) (j-1) r
  simpa only [huangConvolutionTest, ite_eq_right (by omega : j ≠ 0),
    Nat.sub_add_cancel hj, bumpTransform] using h

lemma source_multiplier_vertical (b : HuangBump) (sigma r : ℝ) :
    sourceMultiplierF b ((sigma : ℂ) - Complex.I * (r : ℂ)) =
      bumpTransform b ((r : ℂ) + Complex.I * ((sigma - 1 / 2 : ℝ) : ℂ)) := by
  unfold sourceMultiplierF
  congr 1
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- EXACT shifted inversion used in the original contour proof: all j>=1,
all real sigma/u, actual F^j and the original 1/(2pi) normalization. -/
theorem source_positive_power_shifted_inversion (b : HuangBump) (j : ℕ) (hj : 1 ≤ j)
    (sigma u : ℝ) :
    Integrable (fun r : ℝ => sourceMultiplierF b ((sigma : ℂ) - Complex.I * (r : ℂ)) ^ j) ∧
      (huangConvolutionTest b j u : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ r : ℝ, sourceMultiplierF b ((sigma : ℂ) - Complex.I * (r : ℂ)) ^ j *
          Complex.exp (Complex.I * (r : ℂ) * (u : ℂ) - ((sigma - 1 / 2 : ℝ) : ℂ) * (u : ℂ))) := by
  have h := actual_test_shifted_inversion b j hj (sigma - 1 / 2) u
  simp_rw [actual_test_transform b j hj, ← source_multiplier_vertical] at h
  exact h

end WP.V5.Spectral.ShiftedFourier
