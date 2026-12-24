import Papers.WP.Proof.HigherOrder.V5PoissonExactMoment
import Papers.WP.Proof.HigherOrder.PoissonTaylorGevrey

noncomputable section
namespace WP.HigherOrder
open MeasureTheory

lemma poisson_taylor_raw_error (h R M : ℝ) (hh : 0 < h)
    (hR : 0 < R) (hM : 0 ≤ M) (k N : ℕ) (hk : 1 ≤ k)
    (hν : (k:ℝ)/h ≤ R/8) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 R))
    (hb : ∀z∈Metric.closedBall (0:ℂ) R,‖f z‖ ≤ M) :
    ‖poissonCoefficientOperator h k f-
      poissonCoefficientOperator h k (poissonTaylorPolynomial f ((k:ℂ)/(h:ℂ)) (2*N))‖ ≤
      Analysis.poissonPeakInverse k/(2*Real.pi)*(2*M*(2*((k:ℝ)/h)/R)^(2*N))*
        (∫ θ : ℝ in (-Real.pi)..Real.pi,
          |θ|^(2*N)*Real.exp (-(2/Real.pi^2)*(k:ℝ)*θ^2)) := by
  let ν : ℝ := (k:ℝ)/h
  let T : ℂ → ℂ := poissonTaylorPolynomial f ((k:ℂ)/(h:ℂ)) (2*N)
  let r : ℂ → ℂ := fun u=>f u-T u
  have hν0 : 0 ≤ ν := by dsimp [ν];positivity
  have hνR : (k:ℝ)/h < R := by linarith
  have hfr : AnalyticOnNhd ℂ r (Metric.ball 0 R) := by
    intro z hz
    exact (hf z (Metric.ball_subset_closedBall hz)).sub (poissonTaylorPolynomial_analytic f _ _ z)
  have hcircle (θ : ℝ) (_hθ : θ∈Set.Icc (-Real.pi) Real.pi) :
      ‖r ((ν:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))‖ ≤ (2*M*(2*ν/R)^(2*N))*θ^(2*N) := by
    have ht := poissonTaylorRemainder_circle_bound R M ν hR hM hν0 hν f hf hb N θ
    simpa only [r,T,ν,Complex.ofReal_div,Complex.ofReal_natCast] using ht
  have ht := poisson_circle_exact_moment_bound h R (2*M*(2*ν/R)^(2*N)) hh hR
    (by positivity) k N hk hνR r hfr hcircle
  have hf0 : AnalyticAt ℂ f 0 := hf 0 (by simp [hR.le])
  rw [poissonCoefficientOperator_sub h k f T hf0 (poissonTaylorPolynomial_analytic f _ _ 0)] at ht
  exact ht

lemma poisson_taylor_raw_majorant (h R M : ℝ) (hh : 0 < h) (hR : 0 < R)
    (hM : 0 ≤ M) (k N : ℕ) (hk : 1 ≤ k) :
      Analysis.poissonPeakInverse k/(2*Real.pi)*(2*M*(2*((k:ℝ)/h)/R)^(2*N))*
        (∫ θ : ℝ in (-Real.pi)..Real.pi,
          |θ|^(2*N)*Real.exp (-(2/Real.pi^2)*(k:ℝ)*θ^2)) ≤
      (Real.exp 1*Real.sqrt (Real.pi^3)/(2*Real.pi))*(2*M)*
        (4*Real.pi^2/R^2)^N*(N.factorial:ℝ)*((k:ℝ)/h)^N/h^N := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hc : 0 < (2/Real.pi^2)*(k:ℝ) := by positivity
  have ha (θ : ℝ) : |θ|^(2*N) = θ^(2*N) := by simp only [pow_mul,sq_abs]
  have hm := Analysis.gaussian_circle_moment_factorial ((2/Real.pi^2)*(k:ℝ)) hc N
  have hb : (2:ℝ)/((2/Real.pi^2)*(k:ℝ)) = Real.pi^2/(k:ℝ) := by field_simp
  have hs : 2*Real.pi/((2/Real.pi^2)*(k:ℝ)) = Real.pi^3/(k:ℝ) := by field_simp
  simp only [ha,hb,hs] at hm ⊢
  have ht := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ Analysis.poissonPeakInverse k/(2*Real.pi)*(2*M*(2*((k:ℝ)/h)/R)^(2*N)) by
      positivity [Analysis.poissonPeakInverse_pos k])
  simpa only [neg_mul,mul_assoc] using ht.trans (by simpa only [mul_assoc] using poisson_taylor_moment_scalar h R M hh hR hM k N hk)

end WP.HigherOrder
