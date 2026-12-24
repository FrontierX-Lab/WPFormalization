import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.InverseSinhSine
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.IdentitySpectrumNorm
import Mathlib.MeasureTheory.Integral.Prod

/-! The exact identity term for the original geometrical and spectral trace. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.ActualTraceDeterministic
open Set MeasureTheory DetectorProof LeadingMeasure

set_option maxHeartbeats 1800000 in
-- Integrability uses separate bounds at zero and the exponentially decaying end.
private theorem positive_linear_div_sinh_integrable :
    IntegrableOn (fun u : ℝ => u/Real.sinh (u/2)) (Ioi 0) volume := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let e (u : ℝ) := Real.exp (-(1/2)*u)
  let d := (1-Real.exp (-1))/2
  let C := 2*Real.exp (1/2)+d⁻¹
  have hd : 0 < d := by
    have h := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)
    unfold d
    linarith
  have hC : 0 ≤ C := by unfold C; positivity
  have hePos (u : ℝ) : 0 ≤ e u := (Real.exp_pos _).le
  have hiE : Integrable e μ := integrableOn_exp_mul_Ioi (by norm_num) 0
  have hiU : Integrable (fun u : ℝ => u*e u) μ := by
    change IntegrableOn (fun u : ℝ => u*e u) (Ioi (0:ℝ)) volume
    simpa only [e,Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=1) (b:=1/2)
        (by norm_num) (by norm_num) (by norm_num))
  have hi : Integrable (fun u : ℝ => C*((1+u)*e u)) μ := by
    have h := (hiE.add hiU).const_mul C
    simpa only [add_mul,one_mul,Pi.add_apply] using h
  have hm : Measurable (fun u : ℝ => u/Real.sinh (u/2)) :=
    measurable_id.div (Real.continuous_sinh.measurable.comp (measurable_id.div_const _))
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
  change 0 < u at hu
  have hS : 0 < Real.sinh (u/2) := Real.sinh_pos_iff.mpr (half_pos hu)
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hu.le hS.le)]
  by_cases h₁ : u ≤ 1
  · have hS' : u ≤ 2*Real.sinh (u/2) := by
      have hh := Real.self_le_sinh_iff.mpr (show 0 ≤ u/2 by positivity)
      linarith
    have he : 1 ≤ Real.exp (1/2)*e u := by
      unfold e
      rw [← Real.exp_add,Real.one_le_exp_iff]
      linarith
    calc
      _ ≤ 2 := (div_le_iff₀ hS).mpr hS'
      _ ≤ 2*(Real.exp (1/2)*e u) := by linarith
      _ = (2*Real.exp (1/2))*e u := by ring
      _ ≤ _ := by
        have hK : 2*Real.exp (1/2) ≤ C := le_add_of_nonneg_right (inv_nonneg.mpr hd.le)
        have hx : 1 ≤ 1+u := by linarith
        simpa only [mul_one,mul_assoc] using
          mul_le_mul_of_nonneg_right (mul_le_mul hK hx zero_le_one hC) (hePos u)
  · have h₂ : 1 ≤ u := le_of_not_ge h₁
    have hS' : d*Real.exp (u/2) ≤ Real.sinh (u/2) := by
      have hId : Real.sinh (u/2) = ((1-Real.exp (-u))/2)*Real.exp (u/2) := by
        rw [Real.sinh_eq]
        have he := (Real.exp_add (-u) (u/2)).symm
        rw [show -u+u/2= -(u/2) by ring] at he
        linear_combination he/2
      rw [hId]
      have he := Real.exp_le_exp.mpr (show -u ≤ -1 by linarith)
      exact mul_le_mul_of_nonneg_right (by unfold d; linarith) (Real.exp_pos _).le
    have hEq : u/(d*Real.exp (u/2)) = (u*d⁻¹)*e u := by
      unfold e
      rw [show -(1/2:ℝ)*u = -(u/2) by ring,Real.exp_neg,div_eq_mul_inv,mul_inv_rev]
      ring
    calc
      _ ≤ u/(d*Real.exp (u/2)) :=
        div_le_div_of_nonneg_left hu.le (mul_pos hd (Real.exp_pos _)) hS'
      _ = (u*d⁻¹)*e u := hEq
      _ ≤ _ := by
        have hK : d⁻¹ ≤ C := le_add_of_nonneg_left (by positivity)
        have hx : u ≤ 1+u := by linarith
        rw [mul_comm u]
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right (mul_le_mul hK hx hu.le hC) (hePos u)

set_option maxHeartbeats 1800000 in
-- The identity term changes the order of the differentiated Fourier and Abel integrals.
/-- The original inverse Abel value at zero equals the exact printed
real-axis Selberg identity integral, with both original normalizations. -/
theorem original_abel_identity_eq_real_spectral (b : HuangBump) (q : Polynomial ℝ) :
    identityTerm b q = realSpectralIdentityTerm b q := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let f := huangPolynomialTest b (Polynomial.X*q)
  let p (r : ℝ) := (Polynomial.X*q).eval (leadingRealMultiplier b r : ℝ)
  let N := realPolynomialNorm q
  let D (u : ℝ) := u/Real.sinh (u/2)
  let E (r : ℝ) := |r|^2 * (leadingRealMultiplier b r : ℝ)
  let F (u r : ℝ) := (r*Real.sin (r*u)*p r) / Real.sinh (u/2)
  have hf : Measurable (Function.uncurry F) := by
    have hp : Measurable p :=
      (Polynomial.X*q).continuous.measurable.comp
        (measurable_subtype_coe.comp (leading_real_multiplier_measurable b))
    change Measurable (fun x : ℝ×ℝ =>
      (x.2*Real.sin (x.2*x.1)*p x.2)/Real.sinh (x.1/2))
    have h₁ : Measurable (fun x : ℝ×ℝ => x.2*Real.sin (x.2*x.1)) := by fun_prop
    have h₂ : Measurable (fun x : ℝ×ℝ => Real.sinh (x.1/2)) := by fun_prop
    exact (h₁.mul (hp.comp measurable_snd)).div h₂
  have hN (r : ℝ) : |p r| ≤ (leadingRealMultiplier b r : ℝ)*N := by
    let s := leadingRealMultiplier b r
    have hC : Continuous fun x : ℝ => q.eval x := q.continuous
    have hQ : |q.eval (s:ℝ)| ≤ N :=
      le_csSup (isCompact_Icc.bddAbove_image hC.abs.continuousOn) ⟨_,s.property,rfl⟩
    change |(Polynomial.X*q).eval (s:ℝ)| ≤ (s:ℝ)*N
    rw [Polynomial.eval_mul,Polynomial.eval_X,abs_mul,abs_of_nonneg s.property.1]
    exact mul_le_mul_of_nonneg_left hQ s.property.1
  have hD : Integrable D μ := positive_linear_div_sinh_integrable
  have hE : Integrable E := original_real_frequency_second_moment_integrable b
  have hPos : ∀ᵐ w ∂μ.prod (volume : Measure ℝ), 0 < w.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).2
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioi] with u hu
    exact ae_of_all _ fun _ => hu
  have hI : Integrable (Function.uncurry F) (μ.prod volume) := by
    apply (hD.mul_prod (hE.const_mul N)).mono' hf.aestronglyMeasurable
    filter_upwards [hPos] with w hw
    rcases w with ⟨u,r⟩
    change 0 < u at hw
    have hS : 0 < Real.sinh (u/2) := Real.sinh_pos_iff.mpr (half_pos hw)
    have hSin : |Real.sin (r*u)| ≤ |r| * u := by
      have h : |Real.sin (r*u)| ≤ |r*u| := Real.abs_sin_le_abs
      rwa [abs_mul,abs_of_pos hw] at h
    have hR := mul_le_mul_of_nonneg_left hSin (abs_nonneg r)
    change ‖F u r‖ ≤ D u*(N*E r)
    unfold F
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hS,abs_mul,abs_mul]
    calc
      _ ≤ (|r| * (|r| * u)*((leadingRealMultiplier b r : ℝ)*N))/Real.sinh (u/2) :=
        div_le_div_of_nonneg_right (mul_le_mul hR (hN r) (abs_nonneg _) (by positivity)) hS.le
      _ = _ := by unfold D E; ring
  have hRow (u : ℝ) (hu : 0 < u) :
      deriv f u / √(Real.cosh u - Real.cosh 0) =
        (-(1/(2*Real.pi))/√2)*∫ r, F u r := by
    have hS : 0 < Real.sinh (u/2) := Real.sinh_pos_iff.mpr (half_pos hu)
    have hD : √(Real.cosh u - Real.cosh 0) = √2*Real.sinh (u/2) := by
      have h := Real.cosh_sq_sub_sinh_sq (u/2)
      have hC : Real.cosh u - Real.cosh 0 = 2*Real.sinh (u/2)^2 := by
        rw [show Real.cosh u = Real.cosh (2*(u/2)) by ring_nf,Real.cosh_two_mul,Real.cosh_zero]
        linarith only [h]
      rw [hC,Real.sqrt_mul (by norm_num),Real.sqrt_sq hS.le]
    change deriv (huangPolynomialTest b (Polynomial.X*q)) u / _ = _
    rw [hD, original_polynomial_deriv_sine_inversion b q u]
    unfold F
    rw [integral_div]
    field_simp [Real.pi_ne_zero,hS.ne',(Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne']
    congr 1
    apply integral_congr_ae
    filter_upwards with r
    dsimp only [p]
    rw [mul_comm r u]
  have hCol (r : ℝ) : (∫ u, F u r ∂μ) = r*Real.tanh (Real.pi*r)*p r*Real.pi := by
    have hh (u : ℝ) : F u r = (r*p r) * (Real.sin (r*u) / Real.sinh (u/2)) := by unfold F; ring
    simp_rw [hh, integral_const_mul]
    change (r*p r)*(∫ u in Ioi 0, Real.sin (r*u)/Real.sinh (u/2)) = _
    rw [integral_sine_div_sinh_half]
    ring
  have hCoeff : (-(1/(√2*Real.pi)))*(-(1/(2*Real.pi))/√2) = 1/(4*Real.pi^2) := by
    have hh : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
    field_simp [Real.pi_ne_zero,(Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne']
    nlinarith only [hh]
  unfold identityTerm radialKernel realSpectralIdentityTerm
  change -(1/(√2*Real.pi))*(∫ u, deriv f u / √(Real.cosh u-Real.cosh 0) ∂μ) =
    (1/(4*Real.pi)) * ∫ r, r*Real.tanh (Real.pi*r)*p r
  have hR : (∫ u, deriv f u / √(Real.cosh u-Real.cosh 0) ∂μ) =
      ∫ u, ((-(1/(2*Real.pi))/√2) * (∫ r : ℝ, F u r)) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioi] with u hu
    exact hRow u hu
  rw [hR,integral_const_mul,←mul_assoc,hCoeff,integral_integral_swap hI]
  simp_rw [hCol, integral_mul_const]
  field_simp [Real.pi_ne_zero]

end WP.V5.Spectral.ActualTraceDeterministic
