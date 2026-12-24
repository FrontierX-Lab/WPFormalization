import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.PolynomialFourierDerivative
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The norm of the actual Abel identity term at zero, including its singular endpoint. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.ActualTraceDeterministic
open Set MeasureTheory DetectorProof

private theorem origin_abel_denominator (u : ℝ) (hu : 0 < u) :
    √(Real.cosh u - Real.cosh 0) = √2 * Real.sinh (u/2) := by
  have hs : 0 < Real.sinh (u/2) := Real.sinh_pos_iff.mpr (half_pos hu)
  have h := Real.cosh_sq_sub_sinh_sq (u/2)
  have hc : Real.cosh u - Real.cosh 0 = 2*Real.sinh (u/2)^2 := by
    rw [show Real.cosh u = Real.cosh (2*(u/2)) by ring_nf,Real.cosh_two_mul,Real.cosh_zero]
    linarith only [h]
  rw [hc, Real.sqrt_mul (by norm_num),Real.sqrt_sq hs.le]

private theorem norm_real_polynomial_nonnegative (q : Polynomial ℝ) : 0 ≤ realPolynomialNorm q := by
  unfold realPolynomialNorm
  have h : Continuous fun x : ℝ => |q.eval x| := q.continuous.abs
  exact (abs_nonneg (q.eval 0)).trans
    (le_csSup (isCompact_Icc.bddAbove_image h.continuousOn) ⟨0,by simp,rfl⟩)

set_option maxHeartbeats 1200000 in
-- The split Fourier moment estimates use the exact Abel kernel and its limiting integral.
/-- A single bump-dependent bound for the exact literal Abel value at zero.
The second Fourier moment treats the origin, and the first treats the exponentially decaying tail.
-/
theorem original_abel_identity_bound (b : HuangBump) :
    ∃ I : ℝ, 0 ≤ I ∧ ∀ q : Polynomial ℝ, |identityTerm b q| ≤ I*realPolynomialNorm q := by
  let s : ℝ := √2
  let c : ℝ := 1/(s*Real.pi)
  let d : ℝ := (1-Real.exp (-1))/2
  let F₁ := (1/(2*Real.pi))*∫ r : ℝ, |r| * (LeadingMeasure.leadingRealMultiplier b r : ℝ)
  let F₂ := (1/(2*Real.pi))*∫ r : ℝ, |r|^2 * (LeadingMeasure.leadingRealMultiplier b r : ℝ)
  let A := (2*F₂/s)*Real.exp (1/2)+F₁/(s*d)
  let ν := volume.restrict (Ioi (0:ℝ))
  let e (u : ℝ) := Real.exp (-(1/2)*u)
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hc : 0 ≤ c := by unfold c; positivity
  have hExp1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hd : 0 < d := by unfold d; linarith
  have hF₁ : 0 ≤ F₁ := by
    unfold F₁
    exact mul_nonneg (by positivity) (integral_nonneg fun r =>
      mul_nonneg (abs_nonneg _) (LeadingMeasure.leadingRealMultiplier b r).property.1)
  have hF₂ : 0 ≤ F₂ := by
    unfold F₂
    exact mul_nonneg (by positivity) (integral_nonneg fun r =>
      mul_nonneg (sq_nonneg _) (LeadingMeasure.leadingRealMultiplier b r).property.1)
  have hA : 0 ≤ A := by unfold A; positivity
  have hE : Integrable e ν := integrableOn_exp_mul_Ioi (by norm_num) 0
  refine ⟨c*A*(∫ u, e u ∂ν), ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg hc hA) (integral_nonneg fun _ => (Real.exp_pos _).le)
  intro q
  let f := huangPolynomialTest b (Polynomial.X*q)
  let N := realPolynomialNorm q
  let H (u : ℝ) := deriv f u / √(Real.cosh u-Real.cosh 0)
  have hN : 0 ≤ N := norm_real_polynomial_nonnegative q
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := original_polynomial_test_smooth b (Polynomial.X*q)
  have hM : Measurable H := by
    have hC : Continuous fun u : ℝ => √(Real.cosh u-Real.cosh 0) := by fun_prop
    exact (hf.continuous_deriv (by simp)).measurable.div hC.measurable
  have hDom (u : ℝ) (hu : 0 < u) : ‖H u‖ ≤ A*N*e u := by
    let y := Real.sinh (u/2)
    have hy : 0 < y := Real.sinh_pos_iff.mpr (half_pos hu)
    unfold H
    rw [origin_abel_denominator u hu,Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos hs hy)]
    by_cases hu1 : u ≤ 1
    · have hY : u ≤ 2*y := by
        have h := Real.self_le_sinh_iff.mpr (show 0 ≤ u/2 by positivity)
        dsimp only [y]
        linarith
      have h₁ : |deriv f u| ≤ (F₂*N)*u := by
        simpa only [abs_of_pos hu] using original_polynomial_deriv_linear_bound b q u
      have hSmall : |deriv f u|/(s*y) ≤ (2*F₂/s)*N := by
        apply (div_le_iff₀ (mul_pos hs hy)).mpr
        refine h₁.trans ((mul_le_mul_of_nonneg_left hY (mul_nonneg hF₂ hN)).trans_eq ?_)
        field_simp [hs.ne']
      have hExp : 1 ≤ Real.exp (1/2)*e u := by
        unfold e
        rw [← Real.exp_add,Real.one_le_exp_iff]
        linarith
      calc
        _ ≤ (2*F₂/s)*N := hSmall
        _ ≤ ((2*F₂/s)*N)*(Real.exp (1/2)*e u) :=
          le_mul_of_one_le_right (by positivity) hExp
        _ = ((2*F₂/s)*Real.exp (1/2))*N*e u := by ring
        _ ≤ _ := by
          unfold A
          gcongr
          exact le_add_of_nonneg_right (by positivity)
    · have hU : 1 ≤ u := le_of_not_ge hu1
      have hExp : Real.exp (-u) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have hY : d*Real.exp (u/2) ≤ y := by
        have hIdentity : y = ((1-Real.exp (-u))/2)*Real.exp (u/2) := by
          unfold y
          rw [Real.sinh_eq]
          have h0 := (Real.exp_add (-u) (u/2)).symm
          rw [show -u+u/2 = -(u/2) by ring] at h0
          linear_combination h0/2
        rw [hIdentity]
        exact mul_le_mul_of_nonneg_right (by unfold d; linarith) (Real.exp_pos _).le
      have h₁ : |deriv f u| ≤ F₁*N := original_polynomial_deriv_uniform_bound b q u
      have hLarge : |deriv f u|/(s*y) ≤ (F₁/(s*d))*N*e u := by
        apply (div_le_iff₀ (mul_pos hs hy)).mpr
        refine h₁.trans ?_
        have hExpr : (F₁/(s*d))*N*e u * (s*(d*Real.exp (u/2))) = F₁*N := by
          have hh : e u * Real.exp (u/2) = 1 := by
            unfold e
            rw [← Real.exp_add,show -(1/2:ℝ)*u+u/2=0 by ring,Real.exp_zero]
          calc
            _ = F₁*N*(e u*Real.exp (u/2)) := by field_simp [hs.ne',hd.ne']
            _ = _ := by rw [hh,mul_one]
        rw [←hExpr]
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY hs.le)
        unfold e
        positivity
      apply hLarge.trans
      unfold A
      gcongr
      exact le_add_of_nonneg_left (by positivity)
  have hi : Integrable H ν := by
    apply (hE.const_mul (A*N)).mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
    exact hDom u hu
  have hn : (∫ u, ‖H u‖ ∂ν) ≤ A*N*(∫ u, e u ∂ν) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hi.norm (hE.const_mul _)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
    exact hDom u hu
  change |(-c)*(∫ u, H u ∂ν)| ≤ _
  rw [abs_mul,abs_neg,abs_of_nonneg hc,← Real.norm_eq_abs]
  calc
    _ ≤ c*∫ u, ‖H u‖ ∂ν := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hc
    _ ≤ c*(A*N*(∫ u, e u ∂ν)) := mul_le_mul_of_nonneg_left hn hc
    _ = _ := by ring

end WP.V5.Spectral.ActualTraceDeterministic
