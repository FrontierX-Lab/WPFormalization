import Papers.WP.Proof.Coefficients.V5CoefficientKernelMoments.PGFDerivatives
import Papers.WP.Proof.Coefficients.V5CoefficientKernelMoments.MeanTrigonometry

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.KernelMoments
open Set Filter WP.Coefficients
open scoped Topology

lemma actual_first_moment_hasSum (z : ℝ) (hz : z∈Ioc (0:ℝ) (r 0)) :
    HasSum (fun j : ℕ => (j:ℝ)*tiltedKernelMass z 1 j) (unscaledMean z) := by
  simpa only [Nat.descFactorial_one,iteratedDeriv_one,
    actual_pgf_deriv_one z ⟨hz.1.le,hz.2⟩,Complex.ofReal_re] using
      actual_factorial_moment_hasSum z hz.1 hz.2 1

lemma actual_centered_second_moment_hasSum (z : ℝ) (hz : z∈Ioc (0:ℝ) (r 0)) :
    HasSum (fun j : ℕ => ((j:ℝ)-unscaledMean z)^2*tiltedKernelMass z 1 j)
      (z*deriv unscaledMean z) := by
  have h0 := tiltedKernelMass_hasSum z ⟨hz.1.le,hz.2⟩ 1
  have h1 := actual_first_moment_hasSum z hz
  have h2 := actual_factorial_moment_hasSum z hz.1 hz.2 2
  have hs := (h2.add (h1.mul_left (1-2*unscaledMean z))).add (h0.mul_left ((unscaledMean z)^2))
  convert hs using 1
  · funext j
    rw [Nat.cast_descFactorial_two]
    ring
  · rw [mul_one]
    have hh := actual_pgf_variance_identity z ⟨hz.1.le,hz.2⟩
    nlinarith only [hh]

theorem unscaled_tilted_mean_variance_proof (z : ℝ) (hz : z∈Ioc (0:ℝ) (r 0)) :
    (∀ j : ℕ,0≤tiltedKernelMass z 1 j) ∧ HasSum (tiltedKernelMass z 1) 1 ∧
    HasSum (fun j : ℕ => (j:ℝ)*tiltedKernelMass z 1 j) (unscaledMean z) ∧
    HasSum (fun j : ℕ => ((j:ℝ)-unscaledMean z)^2*tiltedKernelMass z 1 j)
      (z*deriv unscaledMean z) ∧
    unscaledMean z=(3-trigDensity (Real.sqrt (2*z)))/2 ∧
    0<z*deriv unscaledMean z := by
  refine ⟨fun j => tiltedKernelMass_nonneg z ⟨hz.1.le,hz.2⟩ 1 j (by norm_num),
    tiltedKernelMass_hasSum z ⟨hz.1.le,hz.2⟩ 1,
    actual_first_moment_hasSum z hz,actual_centered_second_moment_hasSum z hz,
    actual_unscaled_mean_trig z hz,?_⟩
  exact tiltedKernelVariance_pos z hz.1 hz.2

end WP.V5.CoefficientsVolume.KernelMoments
