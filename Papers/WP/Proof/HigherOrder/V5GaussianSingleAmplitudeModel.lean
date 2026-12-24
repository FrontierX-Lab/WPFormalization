import Papers.WP.Proof.HigherOrder.V5GaussianFixedStationaryIntegral

set_option maxHeartbeats 4800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

def gaussianSingleAmplitudeFamily (f : ℂ → ℂ) (s : ℕ) (w : ℂ) : ℂ :=
  if s=0 then f w else 0

lemma gaussian_single_family_zero (f : ℂ → ℂ) : gaussianSingleAmplitudeFamily f 0=f := rfl

lemma gaussian_single_family_nonzero (f : ℂ → ℂ) (s : ℕ) (hs : s ≠ 0) :
    gaussianSingleAmplitudeFamily f s=(fun _ => 0) := by
  funext w
  exact ite_eq_right hs

lemma gaussian_single_model_coefficient (f : ℂ → ℂ) (m : ℕ) :
    gaussianModelCoefficient (gaussianSingleAmplitudeFamily f) m=
      iteratedDeriv (2*m) f 0/((2:ℂ)^m*(m.factorial:ℂ)) := by
  unfold gaussianModelCoefficient
  rw [Finset.sum_eq_single 0]
  · rw [gaussian_single_family_zero,tsub_zero]
    exact gaussian_even_moment_derivative_identity f m
  · intro s _hs hs0
    rw [gaussian_single_family_nonzero f s hs0]
    simp [WP.coeff]
  · simp

lemma gaussian_single_amplitude_sum (f : ℂ → ℂ) (h r : ℝ) (J : ℕ) :
    (∑ s ∈ Finset.range (J+1),gaussianAmplitudeIntegral (gaussianSingleAmplitudeFamily f) h r s)=
      (Real.sqrt h:ℂ)*(∫ w : ℝ in Icc (-r) r,Real.exp (-(h/2)*w^2) • f (w:ℂ)) := by
  rw [Finset.sum_eq_single 0]
  · simp [gaussianAmplitudeIntegral,gaussianSingleAmplitudeFamily]
  · intro s _hs hs0
    simp [gaussianAmplitudeIntegral,gaussianSingleAmplitudeFamily,hs0]
  · simp

lemma gaussian_single_amplitude_fixed_order (f : ℂ → ℂ) (M R r : ℝ)
    (hM : 0 < M) (hR : 0 < R) (hr : 0 < r) (hrR : r ≤ R/2)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 R))
    (hbound : ∀ w ∈ Metric.closedBall (0:ℂ) R, ‖f w‖ ≤ M) (K : ℕ) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ h : ℝ, H ≤ h →
      ‖(Real.sqrt h:ℂ)*(∫ w : ℝ in Icc (-r) r,Real.exp (-(h/2)*w^2) • f (w:ℂ))-
        (Real.sqrt (2*Real.pi):ℂ)*∑ m ∈ Finset.range (K+1),
          (iteratedDeriv (2*m) f 0/((2:ℂ)^m*(m.factorial:ℂ)))/(h:ℂ)^m‖ ≤ C/h^(K+1) := by
  let F : ℕ → ℂ → ℂ := gaussianSingleAmplitudeFamily f
  have hFa : ∀ s, DifferentiableOn ℂ (F s) (Metric.closedBall 0 R) := by
    intro s
    by_cases hs : s=0
    · subst s
      exact hf
    · simpa only [F,gaussian_single_family_nonzero f s hs] using (differentiableOn_const (c := (0:ℂ)))
  have hFb : ∀ s w, w ∈ Metric.closedBall (0:ℂ) R → ‖F s w‖ ≤ M*1^s*(s.factorial:ℝ)^2 := by
    intro s w hw
    by_cases hs : s=0
    · subst s
      change ‖f w‖ ≤ M*1^0*((0:ℕ).factorial:ℝ)^2
      simpa only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,one_pow] using hbound w hw
    · simp only [F,gaussianSingleAmplitudeFamily,ite_eq_right hs,norm_zero,one_pow,mul_one]
      positivity
  obtain ⟨C,H,hC,hH,herror⟩ := fixed_gaussian_model_inverse_power_error F M 1 R r hM.le zero_le_one hR hr hrR hFa hFb K K le_rfl
  refine ⟨C,H,hC,hH,?_⟩
  intro h hhH
  have he := herror h hhH
  simpa only [F,gaussian_single_amplitude_sum,gaussian_single_model_coefficient] using he

end WP.HigherOrder.V5
