import Papers.WP.Proof.HigherOrder.V5PoissonRawTaylorTail
import Papers.WP.Proof.HigherOrder.PoissonCentralRealGevrey
import Papers.WP.Proof.Statements.Volumes

noncomputable section
namespace WP.HigherOrder.V5

lemma poisson_peak_center_inverse (k : ℕ) :
    Analysis.poissonPeakInverse k = (poissonCenter k)⁻¹ := by
  simp only [Analysis.poissonPeakInverse,poissonCenter,Real.exp_neg,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

lemma poisson_raw_majorant_identity (r ν I : ℝ) (k N : ℕ) :
    (1/Real.pi)/r^(2*N)/(poissonCenter k)*ν^(2*N)*I =
      Analysis.poissonPeakInverse k/(2*Real.pi)*(2*(2*ν/(2*r))^(2*N))*I := by
  have he : 2*ν/(2*r) = ν/r := by ring
  rw [he,div_pow,poisson_peak_center_inverse]
  ring

lemma poisson_raw_majorant_factorial (h r : ℝ) (hh : 0 < h) (hr : 0 < r)
    (k N : ℕ) (hk : 1 ≤ k) :
    (1/Real.pi)/r^(2*N)/(poissonCenter k)*((k:ℝ)/h)^(2*N)*
      (∫ θ : ℝ in (-Real.pi)..Real.pi,
        |θ|^(2*N)*Real.exp (-(2/Real.pi^2)*(k:ℝ)*θ^2)) ≤
      (Real.exp 1*Real.sqrt (Real.pi^3)/Real.pi)*
        (Real.pi^2/r^2)^N*(N.factorial:ℝ)*((k:ℝ)/h)^N/h^N := by
  rw [poisson_raw_majorant_identity]
  have he := poisson_taylor_raw_majorant h (2*r) 1 hh (by positivity) (by norm_num) k N hk
  have hb : 4*Real.pi^2/(2*r)^2 = Real.pi^2/r^2 := by ring
  rw [hb] at he
  convert he using 1 <;> ring

end WP.HigherOrder.V5
