import Papers.WP.Proof.Spectral.MultiplierProperties.Imaginary

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.MultiplierProperties
open Set Filter MeasureTheory ContinuousLinearMap
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.MultiplierExistence
open scoped Topology FourierTransform Convolution ComplexConjugate

/-- Exact frequency conversion from the paper's exp(-iru) normalization. -/
lemma unscaled_eq_fourier (g : ℝ → ℂ) (r : ℝ) :
    (∫ u : ℝ, g u*Complex.exp (-Complex.I*(r:ℂ)*(u:ℂ))) =
      𝓕 g (r/(2*Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards [] with u
  have hr : -2*Real.pi*u*(r/(2*Real.pi)) = -(r*u) := by
    field_simp
  have he : Complex.exp (-Complex.I*(r:ℂ)*(u:ℂ)) =
      Complex.exp (((-2*Real.pi*u*(r/(2*Real.pi)):ℝ):ℂ)*Complex.I) := by
    congr 1
    rw [hr]
    push_cast
    ring
  rw [he,smul_eq_mul,mul_comm]

/-- Any real even integrand has real transform, using the actual negation
change of variables and complex conjugation of the integral. -/
lemma real_even_transform_im (g : ℝ → ℝ) (heven : Function.Even g) (r : ℝ) :
    (∫ u : ℝ, (g u:ℂ)*Complex.exp (-Complex.I*(r:ℂ)*(u:ℂ))).im = 0 := by
  have hev : ∀ u, g (-u) = g u := heven
  apply (RCLike.conj_eq_iff_im (K := ℂ)).mp
  calc
    conj (∫ u : ℝ, (g u:ℂ)*Complex.exp (-Complex.I*(r:ℂ)*(u:ℂ))) =
        ∫ u : ℝ, conj ((g u:ℂ)*Complex.exp (-Complex.I*(r:ℂ)*(u:ℂ))) := integral_conj.symm
    _ = ∫ u : ℝ, (g (-u):ℂ)*Complex.exp (-Complex.I*(r:ℂ)*((-u:ℝ):ℂ)) := by
      apply integral_congr_ae
      filter_upwards [] with u
      simp only [map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,←Complex.exp_conj,hev,Complex.ofReal_neg]
      congr 1
      congr 1
      ring
    _ = ∫ u : ℝ, (g u:ℂ)*Complex.exp (-Complex.I*(r:ℂ)*(u:ℂ)) :=
      integral_neg_eq_self (fun u : ℝ => (g u:ℂ)*Complex.exp (-Complex.I*(r:ℂ)*(u:ℂ))) volume

lemma complex_h_convolution (b : HuangMultiplier) :
    (fun u : ℝ => (b.h u:ℂ)) =
      (fun u : ℝ => (b.b₀ u:ℂ)) ⋆[lsmul ℂ ℂ,volume] (fun u : ℝ => (b.b₀ u:ℂ)) := by
  funext x
  rw [convolution_def]
  simp only [lsmul_apply,smul_eq_mul]
  change Complex.ofReal (∫ v : ℝ, b.b₀ v*b.b₀ (x-v)) = _
  rw [←integral_complex_ofReal]
  simp only [Complex.ofReal_mul]

/-- The fixed self-convolution transforms into the actual square; no
positivity theorem or desired multiplier conclusion is an assumption. -/
lemma f_real_square (b : HuangMultiplier) (r : ℝ) :
    b.f (r:ℂ) =
      (∫ u : ℝ, (b.b₀ u:ℂ)*Complex.exp (-Complex.I*(r:ℂ)*(u:ℂ)))^2 := by
  have hi : Integrable (fun u : ℝ => (b.b₀ u:ℂ)) :=
    (b.smooth.continuous.integrable_of_hasCompactSupport b.compactSupport).ofReal
  change (∫ u : ℝ, (b.h u:ℂ)*Complex.exp (-Complex.I*(r:ℂ)*(u:ℂ))) = _
  rw [unscaled_eq_fourier,complex_h_convolution,
    Real.fourier_smul_convolution_eq hi hi,←unscaled_eq_fourier]
  simp only [smul_eq_mul,pow_two]

lemma f_real_im_zero (b : HuangMultiplier) (r : ℝ) : (b.f (r:ℂ)).im = 0 :=
  real_even_transform_im b.h (multiplier_h_even b) r

lemma f_real_nonneg (b : HuangMultiplier) (r : ℝ) : 0 ≤ (b.f (r:ℂ)).re := by
  rw [f_real_square,pow_two,Complex.mul_re,real_even_transform_im b.b₀ b.even r]
  simp only [mul_zero,sub_zero]
  exact mul_self_nonneg _

lemma f_real_norm_le_one (b : HuangMultiplier) (r : ℝ) : ‖b.f (r:ℂ)‖ ≤ 1 := by
  change ‖∫ u : ℝ, (b.h u:ℂ)*Complex.exp (-Complex.I*(r:ℂ)*(u:ℂ))‖ ≤ _
  calc
    _ ≤ ∫ u : ℝ, ‖(b.h u:ℂ)*Complex.exp (-Complex.I*(r:ℂ)*(u:ℂ))‖ := norm_integral_le_integral_norm _
    _ = ∫ u : ℝ, b.h u := by
      apply integral_congr_ae
      filter_upwards [] with u
      have he : ‖Complex.exp (-Complex.I*(r:ℂ)*(u:ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        simp [Complex.mul_re,Complex.mul_im]
      rw [norm_mul,he,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (multiplier_h_nonneg b u)]
    _ = 1 := b.integral_h

lemma real_axis (b : HuangMultiplier) (r : ℝ) :
    (b.f (r:ℂ)).im = 0 ∧ 0 ≤ (b.f (r:ℂ)).re ∧ (b.f (r:ℂ)).re ≤ 1 := by
  exact ⟨f_real_im_zero b r,f_real_nonneg b r,
    (Complex.re_le_norm _).trans (f_real_norm_le_one b r)⟩

/-- EXACT whole original properties head. No original properties proof,
new assumption, field, admission or external leaf is consumed. -/
theorem properties_proved (b : HuangMultiplier) :
    ContDiff ℝ (⊤ : ℕ∞) b.h ∧ Function.Even b.h ∧ (∀ u, 0 ≤ b.h u) ∧
    (∀ τ : ℝ, b.f (Complex.I * (τ : ℂ)) = (b.imaginaryValue τ : ℂ)) ∧
    (∀ r : ℝ, (b.f (r : ℂ)).im = 0 ∧ 0 ≤ (b.f (r : ℂ)).re ∧
      (b.f (r : ℂ)).re ≤ 1) ∧
    StrictMonoOn b.imaginaryValue (Ioi 0) ∧ 1 < b.endpoint := by
  exact ⟨multiplier_h_smooth b,multiplier_h_even b,multiplier_h_nonneg b,
    imaginary_axis b,real_axis b,imaginaryValue_strictMono b,endpoint_gt_one b⟩

#print axioms unscaled_eq_fourier
#print axioms real_even_transform_im
#print axioms complex_h_convolution
#print axioms f_real_square
#print axioms f_real_im_zero
#print axioms f_real_nonneg
#print axioms f_real_norm_le_one
#print axioms real_axis
#print axioms properties_proved
end WP.V5.Spectral.MultiplierProperties
