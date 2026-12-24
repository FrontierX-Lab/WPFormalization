import Papers.WP.Proof.Spectral.Huang.Mean.SmoothPolynomialCertificate.NormTools

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.WeightedExtension
open Set MeasureTheory Polynomial WP.V5.Task2.CriticalMoving
open scoped Topology

lemma cosine_integrable (a : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (j : ℕ) :
    IntervalIntegrable (fun θ => f (a*(1+Real.cos θ)/2)*Real.cos ((j:ℝ)*θ)) volume 0 Real.pi := by
  apply Continuous.intervalIntegrable
  fun_prop

lemma coefficient_sub (a : ℝ) (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (j : ℕ) :
    shiftedChebyshevCoefficient a (fun x => f x-g x) j =
      shiftedChebyshevCoefficient a f j-shiftedChebyshevCoefficient a g j := by
  unfold shiftedChebyshevCoefficient
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (cosine_integrable a f hf j) (cosine_integrable a g hg j)]
  ring

lemma truncation_sub (a : ℝ) (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (Q : ℕ) :
    shiftedChebyshevTruncation a (fun x => f x-g x) Q =
      shiftedChebyshevTruncation a f Q-shiftedChebyshevTruncation a g Q := by
  simp only [shiftedChebyshevTruncation,coefficient_sub a f g hf hg,map_sub,sub_mul,
    Finset.sum_sub_distrib]

end WP.V5.Spectral.WeightedExtension
