import Papers.WP.Proof.Spectral.Huang.OrbitalMoments.Measure
import Papers.WP.Proof.Spectral.Funnel.LaplaceIntegrability.MeasurePairing
import Papers.WP.Proof.Spectral.Funnel.ComplexLaplace.Kernel

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ActualOrbitalMoments
open MeasureTheory Set Complex Filter ShiftedFourier FunnelLaplace PositiveOrbital ComplexLaplace
open scoped CompactlySupported

def fourierLaplaceKernel (b : HuangBump) (j : ℕ) (sigma : ℝ) (p : ℝ × ℝ) : ℂ :=
  sourceMultiplierF b ((sigma : ℂ) - Complex.I * (p.1 : ℂ)) ^ j *
    kernel ((sigma : ℂ) - Complex.I * (p.1 : ℂ)) p.2

lemma fourier_laplace_kernel_norm (b : HuangBump) (j : ℕ) (sigma : ℝ) (p : ℝ × ℝ) :
    ‖fourierLaplaceKernel b j sigma p‖ =
      ‖sourceMultiplierF b ((sigma : ℂ) - Complex.I * (p.1 : ℂ)) ^ j‖ * realLaplace sigma p.2 := by
  rw [fourierLaplaceKernel, norm_mul, kernel_norm]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero]

/-- Absolute product integrability comes from genuine shifted Fourier
integrability and the actual compact-Riesz measure's OWN Laplace bound. -/
theorem actual_fourier_laplace_integrable (mu : Measure ℝ) [IsLocallyFiniteMeasure mu]
    (hmu : ∀ phi : C_c(ℝ, ℝ), (∫ u, phi u ∂mu) = orbitalPairing phi)
    (b : HuangBump) (j : ℕ) (hj : 1 ≤ j) (sigma : ℝ) (hsigma : 1 < sigma) :
    Integrable (fourierLaplaceKernel b j sigma) (volume.prod mu) := by
  have hf := (source_positive_power_shifted_inversion b j hj sigma 0).1
  have hl := (represented_measure_laplace mu hmu sigma hsigma).1
  have hh : AEStronglyMeasurable (fourierLaplaceKernel b j sigma) (volume.prod mu) := by
    have hk : Continuous (fun p : ℝ × ℝ => kernel ((sigma : ℂ) - Complex.I * (p.1 : ℂ)) p.2) := by
      unfold kernel
      fun_prop
    exact hf.aestronglyMeasurable.comp_fst.mul hk.aestronglyMeasurable
  apply (hf.norm.mul_prod hl).mono' hh
  exact Eventually.of_forall (fun p => (fourier_laplace_kernel_norm b j sigma p).le)

/-- Exact original phase; abs only records the original even test convention. -/
lemma fourier_laplace_kernel_phase (b : HuangBump) (j : ℕ) (sigma r u : ℝ) :
    fourierLaplaceKernel b j sigma (r, u) =
      sourceMultiplierF b ((sigma : ℂ) - Complex.I * (r : ℂ)) ^ j *
        Complex.exp (Complex.I * (r : ℂ) * ((|u| : ℝ) : ℂ) -
          ((sigma - 1 / 2 : ℝ) : ℂ) * ((|u| : ℝ) : ℂ)) := by
  unfold fourierLaplaceKernel kernel
  congr 2
  push_cast
  ring

/-- Genuine Fubini for EVERY positive source power, with the SAME actual
compactly represented measure, not an interchange-result field. -/
theorem represented_measure_positive_moment_fourier (mu : Measure ℝ) [IsLocallyFiniteMeasure mu]
    (hmu : ∀ phi : C_c(ℝ, ℝ), (∫ u, phi u ∂mu) = orbitalPairing phi)
    (b : HuangBump) (j : ℕ) (hj : 1 ≤ j) (sigma : ℝ) (hsigma : 1 < sigma) :
    ((∫ u, huangConvolutionTest b j u ∂mu : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ r : ℝ, sourceMultiplierF b ((sigma : ℂ) - Complex.I * (r : ℂ)) ^ j *
          measureTransform mu ((sigma : ℂ) - Complex.I * (r : ℂ))) := by
  have hi := actual_fourier_laplace_integrable mu hmu b j hj sigma hsigma
  have hswap := integral_integral_swap (f := fun (r u : ℝ) => fourierLaplaceKernel b j sigma (r, u)) hi
  obtain ⟨L, B, _hL, _hB, _ha, ht⟩ := CriticalCountProof.actual_bump_tests b
  have heven := (ht j hj).2.2.2.1
  have hpos (u : ℝ) : huangConvolutionTest b j (|u|) = huangConvolutionTest b j u := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, heven]
  have hu (u : ℝ) : (huangConvolutionTest b j u : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ r : ℝ, fourierLaplaceKernel b j sigma (r, u)) := by
    have h := (source_positive_power_shifted_inversion b j hj sigma (|u|)).2
    simp_rw [← fourier_laplace_kernel_phase] at h
    rw [hpos] at h
    exact h
  rw [← integral_complex_ofReal]
  simp_rw [hu]
  rw [integral_const_mul, ← hswap]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with r
  change (∫ u, sourceMultiplierF b ((sigma : ℂ) - Complex.I * (r : ℂ)) ^ j *
    kernel ((sigma : ℂ) - Complex.I * (r : ℂ)) u ∂mu) = _
  exact integral_const_mul _ _

end WP.V5.Spectral.ActualOrbitalMoments
