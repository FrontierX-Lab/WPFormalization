import Papers.WP.Proof.HigherOrder.V5ActualGaussianAmplitudeBounds
import Papers.WP.Proof.HigherOrder.V5GaussianGevreyOne
import Papers.WP.Proof.Volumes.CriticalGaussianModel

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.Analysis.V5 WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology ENNReal

lemma gaussian_even_factorial_decomposition (m : ℕ) :
    (2*m).factorial=2^m*m.factorial*Nat.doubleFactorial (2*m-1) := by
  by_cases hm : m=0
  · subst m;norm_num
  have hn : (2*m-1)+1=2*m := by omega
  calc
    (2*m).factorial = ((2*m-1)+1).factorial := congrArg Nat.factorial hn.symm
    _ = Nat.doubleFactorial ((2*m-1)+1)*Nat.doubleFactorial (2*m-1) := Nat.factorial_eq_mul_doubleFactorial _
    _ = Nat.doubleFactorial (2*m)*Nat.doubleFactorial (2*m-1) := by rw [hn]
    _ = _ := by rw [Nat.doubleFactorial_two_mul]

lemma gaussian_even_moment_derivative_identity (f : ℂ → ℂ) (m : ℕ) :
    WP.coeff f (2*m)*(Nat.doubleFactorial (2*m-1):ℂ)=
      iteratedDeriv (2*m) f 0/((2:ℂ)^m*(m.factorial:ℂ)) := by
  have hn : (Nat.doubleFactorial (2*m-1):ℂ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos (2*m-1)).ne'
  have hfac : ((2*m).factorial:ℂ)=(2:ℂ)^m*(m.factorial:ℂ)*(Nat.doubleFactorial (2*m-1):ℂ) := by
    exact_mod_cast gaussian_even_factorial_decomposition m
  rw [WP.coeff,hfac]
  field_simp

/-- Exact equality with the prescribed derivative/factorial numerator. The
older Gaussian functional is used through this proved finite identity. -/
lemma gaussian_numerator_eq_model_coefficient (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ) (n : ℕ) (Y : ℂ) :
    gaussianNumeratorCoefficient L D n Y=
      gaussianModelCoefficient (fun s w => gaussianTransformedAmplitude L D s (Y,w)) n := by
  unfold gaussianNumeratorCoefficient gaussianModelCoefficient
  apply Finset.sum_congr rfl
  intro s _hs
  exact (gaussian_even_moment_derivative_identity _ (n-s)).symm

lemma gaussian_numerator_coefficient_analytic (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (hT : ∀ s, AnalyticOnNhd ℂ (gaussianTransformedAmplitude L D s)
      (D.domain ×ˢ Metric.ball 0 (2*D.radius))) (n : ℕ) :
    AnalyticOnNhd ℂ (gaussianNumeratorCoefficient L D n) D.domain := by
  have he : gaussianNumeratorCoefficient L D n=(fun Y : ℂ =>
      gaussianModelCoefficient (fun s w => gaussianTransformedAmplitude L D s (Y,w)) n) :=
    funext (gaussian_numerator_eq_model_coefficient p Ω U S Bc Yc ν D L n)
  rw [he]
  intro Y hY
  exact gaussian_model_coefficient_parameter_analyticAt (fun s => gaussianTransformedAmplitude L D s) Y n
    (fun s => hT s (Y,0) ⟨hY,Metric.mem_ball_self (mul_pos (by norm_num) D.radius_pos)⟩)

lemma gaussian_transformed_norm_le_raw (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (s : ℕ) (Y : ℂ) (hY : Y ∈ D.domain) (w : ℂ) (hw : w ∈ Metric.ball (0:ℂ) (2*D.radius)) :
    ENNReal.ofReal ‖gaussianTransformedAmplitude L D s (Y,w)‖ ≤ rawGaussianAmplitudeNorm L D s :=
  le_iSup_of_le Y (le_iSup_of_le hY (le_iSup_of_le w (le_iSup_of_le hw le_rfl)))

lemma gaussian_numerator_coefficient_gevrey_one (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hT : ∀ s, AnalyticOnNhd ℂ (gaussianTransformedAmplitude L D s)
      (D.domain ×ˢ Metric.ball 0 (2*D.radius)))
    (hraw : ∀ s, rawGaussianAmplitudeNorm L D s ≤ ENNReal.ofReal (C*B^s*(s.factorial:ℝ)))
    (n : ℕ) (Y : ℂ) (hY : Y ∈ D.domain) :
    ‖gaussianNumeratorCoefficient L D n Y‖ ≤ C*(2*max B (2/D.radius^2))^n*(n.factorial:ℝ) := by
  have hpoint (s : ℕ) (w : ℂ) (hw : ‖w‖ < 2*D.radius) :
      ‖gaussianTransformedAmplitude L D s (Y,w)‖ ≤ C*B^s*(s.factorial:ℝ) := by
    apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ C*B^s*(s.factorial:ℝ) by positivity)).mp
    exact (gaussian_transformed_norm_le_raw p Ω U S Bc Yc ν D L s Y hY w
      (by simpa only [Metric.mem_ball,dist_zero_right] using hw)).trans (hraw s)
  have hdiff (s : ℕ) : DifferentiableOn ℂ (fun w : ℂ => gaussianTransformedAmplitude L D s (Y,w))
      (Metric.closedBall 0 D.radius) := by
    intro w hw
    have hwn : ‖w‖ ≤ D.radius := by simpa only [Metric.mem_closedBall,dist_zero_right] using hw
    have hw2 : w ∈ Metric.ball (0:ℂ) (2*D.radius) := by
      have hr := D.radius_pos
      simpa only [Metric.mem_ball,dist_zero_right] using hwn.trans_lt (by linarith only [hr])
    exact (hT s (Y,w) ⟨hY,hw2⟩).curry_right.differentiableAt.differentiableWithinAt
  rw [gaussian_numerator_eq_model_coefficient p Ω U S Bc Yc ν D L n Y]
  apply gaussian_model_coefficients_gevrey_one _ C B D.radius hC hB D.radius_pos hdiff
  intro s w hw
  have hwn : ‖w‖=D.radius := by simpa only [Metric.mem_sphere,dist_zero_right] using hw
  have hw2 : ‖w‖ < 2*D.radius := by rw [hwn];have hr := D.radius_pos;linarith only [hr]
  exact hpoint s w hw2

end WP.HigherOrder.V5
