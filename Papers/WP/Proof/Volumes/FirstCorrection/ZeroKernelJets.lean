import Papers.WP.Proof.Analysis.KernelZeroValues
import Papers.WP.Proof.Analysis.FirstKernelRoot
import Papers.WP.Proof.Analysis.CoefficientScaling

/-! Exact jets of the actual zero-parameter normalized kernel. The differential
recurrence is derived from the proved integral-kernel identity and H = -3 K'. -/
noncomputable section
namespace WP.Analysis
open Set

lemma zero_kernel_pi_root : K 0 (((Real.pi^2/2 : ℝ)) : ℂ) = 0 := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs := rootKernel_sine (Real.pi : ℂ)
  have hsin : Complex.sin (Real.pi : ℂ) = 0 := by
    rw [← Complex.ofReal_sin, Real.sin_pi, Complex.ofReal_zero]
  rw [hsin] at hs
  have he := (mul_eq_zero.mp hs).resolve_left hp
  change K 0 ((Real.pi : ℂ)^2/2) = 0 at he
  simpa only [Complex.ofReal_zero, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_ofNat] using he

lemma zero_kernel_radius : r 0 = Real.pi^2/2 := by
  exact (K_zero_unique_interval 0 (Real.pi^2/2) ⟨le_rfl, y₀_pos⟩
    ⟨by positivity, by simp⟩ zero_kernel_pi_root).symm

lemma barK_zero_parameter_fun : barK 0 = fun z : ℂ => K 0 ((Real.pi : ℂ)^2/2*z) := by
  funext z
  simp [barK, ne_of_lt y₀_pos, a_zero, zero_kernel_radius]

lemma barK_zero_parameter_iterated (n : ℕ) (z : ℂ) :
    iteratedDeriv n (barK 0) z = ((Real.pi : ℂ)^2/2)^n *
      iteratedDeriv n (K 0) (((Real.pi : ℂ)^2/2)*z) := by
  rw [barK_zero_parameter_fun, iteratedDeriv_comp_mul_left]

lemma zero_kernel_ode (z : ℂ) :
    2*z*iteratedDeriv 2 (K 0) z + 3*deriv (K 0) z + K 0 z = 0 := by
  have hH : H 0 = fun w : ℂ => -3*deriv (K 0) w := funext H_zero_eq_K_deriv
  have hd : deriv (H 0) z = -3*iteratedDeriv 2 (K 0) z := by
    rw [hH, deriv_const_mul_field]
    simp only [show 2 = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_zero]
  have he := kernel_differential 0 z
  rw [H_zero_eq_K_deriv, hd] at he
  linear_combination he

lemma barK_zero_ode (z : ℂ) :
    4*z*iteratedDeriv 2 (barK 0) z + 6*iteratedDeriv 1 (barK 0) z +
      (Real.pi : ℂ)^2*barK 0 z = 0 := by
  have he := zero_kernel_ode (((Real.pi : ℂ)^2/2)*z)
  rw [barK_zero_parameter_iterated, barK_zero_parameter_iterated, barK_zero_parameter_fun]
  simp only [iteratedDeriv_one, pow_one]
  linear_combination (Real.pi : ℂ)^2 * he

lemma barK_zero_derivative_recurrence (n : ℕ) (z : ℂ) :
    4*z*iteratedDeriv (n+2) (barK 0) z + (4*(n : ℂ)+6)*iteratedDeriv (n+1) (barK 0) z +
      (Real.pi : ℂ)^2*iteratedDeriv n (barK 0) z = 0 := by
  have hdiff (k : ℕ) : Differentiable ℂ (iteratedDeriv k (barK 0)) := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using barK_differentiable 0
    | succ k ih => simpa only [iteratedDeriv_succ] using ih.deriv
  have hd (k : ℕ) (w : ℂ) :
      HasDerivAt (iteratedDeriv k (barK 0)) (iteratedDeriv (k+1) (barK 0) w) w := by
    rw [iteratedDeriv_succ]
    exact (hdiff k w).hasDerivAt
  induction n generalizing z with
  | zero => simpa only [Nat.cast_zero, mul_zero, zero_add, iteratedDeriv_zero] using barK_zero_ode z
  | succ n ih =>
    have hfun : (fun w : ℂ => 4*w*iteratedDeriv (n+2) (barK 0) w +
        (4*(n : ℂ)+6)*iteratedDeriv (n+1) (barK 0) w +
        (Real.pi : ℂ)^2*iteratedDeriv n (barK 0) w) = fun _ => 0 := funext ih
    have h := ((((hasDerivAt_id z).const_mul 4).mul (hd (n+2) z)).add
      ((hd (n+1) z).const_mul (4*(n : ℂ)+6))).add ((hd n z).const_mul ((Real.pi : ℂ)^2))
    change HasDerivAt (fun w : ℂ => 4*w*iteratedDeriv (n+2) (barK 0) w +
      (4*(n : ℂ)+6)*iteratedDeriv (n+1) (barK 0) w +
      (Real.pi : ℂ)^2*iteratedDeriv n (barK 0) w) _ z at h
    rw [hfun] at h
    have he := h.unique (hasDerivAt_const z (0 : ℂ))
    simp only [Nat.cast_add, Nat.cast_one]
    simp only [id_eq, Nat.add_assoc, Nat.reduceAdd] at he ⊢
    linear_combination he

lemma barK_zero_jet_zero : iteratedDeriv 0 (barK 0) 1 = 0 := by
  simp only [iteratedDeriv_zero, barK_zero_parameter_fun, mul_one]
  simpa only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat] using zero_kernel_pi_root

lemma barK_zero_jet_one : iteratedDeriv 1 (barK 0) 1 = -(1/2 : ℂ) := by
  have hd := K_zero_sine_derivative (Real.pi : ℂ)
  have hz : K 0 ((Real.pi : ℂ)^2/2) = 0 := by
    simpa only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat] using zero_kernel_pi_root
  have hc : Complex.cos (Real.pi : ℂ) = -1 := by rw [← Complex.ofReal_cos, Real.cos_pi]; norm_num
  rw [hz, hc, zero_add] at hd
  rw [barK_zero_parameter_iterated]
  simp only [pow_one, mul_one, iteratedDeriv_one]
  linear_combination (1/2 : ℂ)*hd

lemma barK_zero_jet_two : iteratedDeriv 2 (barK 0) 1 = (3/4 : ℂ) := by
  have h := barK_zero_derivative_recurrence 0 1
  norm_num only [Nat.cast_zero, mul_zero, zero_add, Nat.reduceAdd, mul_one,
    barK_zero_jet_zero, barK_zero_jet_one] at h
  linear_combination (1/4 : ℂ)*h

lemma barK_zero_jet_three :
    iteratedDeriv 3 (barK 0) 1 = ((Real.pi : ℂ)^2-15)/8 := by
  have h := barK_zero_derivative_recurrence 1 1
  norm_num only [Nat.cast_one, mul_one, Nat.reduceAdd, barK_zero_jet_one, barK_zero_jet_two] at h
  linear_combination (1/4 : ℂ)*h

lemma barK_zero_jet_four :
    iteratedDeriv 4 (barK 0) 1 = (105-10*(Real.pi : ℂ)^2)/16 := by
  have h := barK_zero_derivative_recurrence 2 1
  norm_num only [Nat.cast_ofNat, mul_one, Nat.reduceAdd, barK_zero_jet_two, barK_zero_jet_three] at h
  linear_combination (1/4 : ℂ)*h

lemma barK_zero_jet_five :
    iteratedDeriv 5 (barK 0) 1 = (-945+105*(Real.pi : ℂ)^2-(Real.pi : ℂ)^4)/32 := by
  have h := barK_zero_derivative_recurrence 3 1
  norm_num only [Nat.cast_ofNat, mul_one, Nat.reduceAdd, barK_zero_jet_three, barK_zero_jet_four] at h
  linear_combination (1/4 : ℂ)*h

lemma barH_zero_eq_barK_deriv :
    barH 0 = fun z : ℂ => (-6/(Real.pi : ℂ)^2)*deriv (barK 0) z := by
  funext z
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd := barK_zero_parameter_iterated 1 z
  simp only [iteratedDeriv_one, pow_one] at hd
  rw [hd]
  simp only [barH, ne_of_lt y₀_pos, ite_false, a_zero, Complex.ofReal_one, div_one,
    zero_kernel_radius, Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat, H_zero_eq_K_deriv]
  field_simp
  ring

lemma barH_zero_parameter_iterated (n : ℕ) (z : ℂ) :
    iteratedDeriv n (barH 0) z = (-6/(Real.pi : ℂ)^2)*iteratedDeriv (n+1) (barK 0) z := by
  rw [barH_zero_eq_barK_deriv, iteratedDeriv_const_mul_field, ← iteratedDeriv_succ']

end WP.Analysis
