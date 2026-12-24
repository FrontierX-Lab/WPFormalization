import Papers.WP.Proof.HigherOrder.PoissonCoefficientOperator

set_option maxHeartbeats 1000000
noncomputable section
namespace WP.HigherOrder.V5
open Set

lemma poisson_coefficient_add (h : ℝ) (k : ℕ) (f g : ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    poissonCoefficientOperator h k (fun z => f z+g z) =
      poissonCoefficientOperator h k f+poissonCoefficientOperator h k g := by
  unfold poissonCoefficientOperator
  have hex : AnalyticAt ℂ (fun z : ℂ => Complex.exp ((h:ℂ)*z)) 0 := by fun_prop
  have he : (fun z : ℂ => Complex.exp ((h:ℂ)*z)*(f z+g z)) =
      (fun z => Complex.exp ((h:ℂ)*z)*f z+Complex.exp ((h:ℂ)*z)*g z) := by funext z;ring
  have hTaylor := WP.Analysis.taylor_add
    (f := fun z : ℂ => Complex.exp ((h:ℂ)*z)*f z)
    (g := fun z : ℂ => Complex.exp ((h:ℂ)*z)*g z) (hex.mul hf) (hex.mul hg)
  rw [he,←WP.Analysis.taylor_coeff,hTaylor,map_add]
  simp only [WP.Analysis.taylor_coeff]
  ring

lemma poisson_coefficient_constant (h : ℝ) (hh : h ≠ 0) (k : ℕ) (c : ℂ) :
    poissonCoefficientOperator h k (fun _ => c) = c := by
  have he := poissonCoefficientOperator_const_mul h k c (fun z : ℂ => z^0)
  simp only [pow_zero,mul_one] at he
  rw [he]
  have ht := poissonCoefficientOperator_monomial h hh k 0
  simpa only [pow_zero,Nat.descFactorial_zero,Nat.cast_one,div_one,mul_one] using congrArg (fun z => c*z) ht

lemma small_index_retained_poisson_polynomial (h : ℝ) (hh : 0 < h) (k : ℕ) (s2 d1 ell : ℂ) :
    poissonCoefficientOperator (2*h) k (fun z : ℂ => 1+(h:ℂ)*s2*z^2+d1*z+ell/(h:ℂ)) =
      1+((s2/4)*(k:ℂ)*((k:ℂ)-1)+(d1/2)*(k:ℂ)+ell)/(h:ℂ) := by
  have htwo : 2*h ≠ 0 := by positivity
  have he : (fun z : ℂ => 1+(h:ℂ)*s2*z^2+d1*z+ell/(h:ℂ)) =
      (fun z => ((1+ell/(h:ℂ))+(d1*z^1))+((h:ℂ)*s2)*z^2) := by funext z;ring
  rw [he,poisson_coefficient_add _ _ _ _ (by fun_prop) (by fun_prop),
    poisson_coefficient_add _ _ _ _ (by fun_prop) (by fun_prop),poisson_coefficient_constant _ htwo,
    poissonCoefficientOperator_const_mul,poissonCoefficientOperator_const_mul,
    poissonCoefficientOperator_monomial _ htwo,poissonCoefficientOperator_monomial _ htwo]
  have hdesc : (k.descFactorial 2:ℂ) = (k:ℂ)*((k:ℂ)-1) := by
    rw [Nat.descFactorial_succ,Nat.descFactorial_one]
    cases k with
    | zero => norm_num
    | succ k => rw [Nat.succ_sub_one];push_cast;ring
  rw [hdesc,Nat.descFactorial_one]
  push_cast
  field_simp
  ring

/-- The source's shrinking-circle argument uses the exact finite falling-factorial
formula, so the coefficient estimate has no extra square-root-of-k loss. -/
lemma small_index_poisson_remainder_bound (h r C D : ℝ) (hh : 1 ≤ h) (hr : 0 < r)
    (hCr : 0 ≤ C) (hD : 0 ≤ D) (hlarge : 4/r^2 ≤ h) (k : ℕ)
    (hk : ((k:ℝ)+1)^2 ≤ 4*h) (E : ℂ → ℂ)
    (hEa : AnalyticOnNhd ℂ E (Metric.closedBall 0 r))
    (hEb : ∀ z ∈ Metric.closedBall (0:ℂ) r,
      ‖E z‖ ≤ C*(h*‖z‖^3+h^2*‖z‖^4+‖z‖^2+‖z‖/h+1/h^2)*
        Real.exp (D*h*‖z‖^2+D*‖z‖)) :
    ‖poissonCoefficientOperator (2*h) k E‖ ≤ 10*C*Real.exp (6*D)*((k:ℝ)+1)^4/h^2 := by
  have hhp : 0 < h := zero_lt_one.trans_le hh
  let t : ℝ := (k:ℝ)+1
  let R : ℝ := t/h
  have ht : 1 ≤ t := by dsimp [t];linarith [Nat.cast_nonneg (α := ℝ) k]
  have hR : 0 < R := by dsimp [R];positivity
  have hRr : R ≤ r := by
    apply (div_le_iff₀ hhp).mpr
    have he : t^2 ≤ (r*h)^2 := by
      have h4 : 4 ≤ h*r^2 := (div_le_iff₀ (sq_pos_of_pos hr)).mp hlarge
      nlinarith [mul_le_mul_of_nonneg_right h4 hhp.le]
    nlinarith [show 0 < r*h by positivity]
  have hR2 : R ≤ 2 := by
    dsimp [R]
    apply (div_le_iff₀ hhp).mpr
    nlinarith [show h ≤ h^2 by nlinarith]
  have hhR2 : h*R^2 ≤ 4 := by
    dsimp [R]
    apply (le_of_eq (show h*(t/h)^2=t^2/h by field_simp)).trans
    exact (div_le_iff₀ hhp).mpr hk
  let A := 5*C*Real.exp (6*D)*t^4/h^2
  have hA : 0 ≤ A := by dsimp [A];positivity
  have hRwindow : (k:ℝ)/(2*h) ≤ R/2 := by dsimp [R,t];field_simp;linarith
  have hop := poissonCoefficientOperator_norm_le (2*h) R A (by positivity) hR hA k hRwindow E
    (hEa.mono (Metric.closedBall_subset_closedBall hRr)) (by
      intro z hz
      have hzR : ‖z‖ = R := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
      have hzsmall : z ∈ Metric.closedBall (0:ℂ) r := by
        rw [Metric.mem_closedBall,dist_zero_right,hzR]
        exact hRr
      have hb := hEb z hzsmall
      rw [hzR] at hb
      have hexp : D*h*R^2+D*R ≤ 6*D := by nlinarith [mul_le_mul_of_nonneg_left hhR2 hD,mul_le_mul_of_nonneg_left hR2 hD]
      have hpoly : h*R^3+h^2*R^4+R^2+R/h+1/h^2 ≤ 5*t^4/h^2 := by
        have he : h*R^3+h^2*R^4+R^2+R/h+1/h^2 = (t^3+t^4+t^2+t+1)/h^2 := by
          dsimp [R]
          field_simp
        rw [he]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have ht3 := pow_le_pow_right₀ ht (show 3 ≤ 4 by omega)
        have ht2 := pow_le_pow_right₀ ht (show 2 ≤ 4 by omega)
        have ht1 := pow_le_pow_right₀ ht (show 1 ≤ 4 by omega)
        have ht0 : 1 ≤ t^4 := one_le_pow₀ ht
        simp only [pow_one] at ht1
        linarith
      apply hb.trans
      change _ ≤ 5*C*Real.exp (6*D)*t^4/h^2
      calc
        _ ≤ C*(5*t^4/h^2)*Real.exp (6*D) := by gcongr
        _ = _ := by ring)
  calc
    _ ≤ 2*A := hop
    _ = _ := by dsimp [A,t];ring

end WP.HigherOrder.V5
