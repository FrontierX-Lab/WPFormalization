import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.PolynomialFourierDerivative

/-! The original real-axis Plancherel expression in J.6(iii). -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.ActualTraceDeterministic
open Set MeasureTheory DetectorProof LeadingMeasure

/-- The exact real-axis Fourier expression for the identity term in J.6. -/
def realSpectralIdentityTerm (b : HuangBump) (q : Polynomial ℝ) : ℝ :=
  (1/(4*Real.pi))*∫ r : ℝ,
    r*Real.tanh (Real.pi*r)*(Polynomial.X*q).eval (leadingRealMultiplier b r : ℝ)

set_option maxHeartbeats 1000000 in
-- The norm bound expands the spectral identity and compares its absolute integrals.
/-- The printed real-axis identity integral is absolutely convergent and
has the required bump-dependent quotient norm bound. -/
theorem original_real_spectral_identity_bound (b : HuangBump) :
    ∃ I : ℝ, 0 ≤ I ∧ ∀ q : Polynomial ℝ,
      Integrable (fun r : ℝ => r*Real.tanh (Real.pi*r)*
        (Polynomial.X*q).eval (leadingRealMultiplier b r : ℝ)) ∧
      |realSpectralIdentityTerm b q| ≤ I*realPolynomialNorm q := by
  let E (r : ℝ) := |r| * (leadingRealMultiplier b r : ℝ)
  let C : ℝ := 1/(4*Real.pi)
  have hC : 0 ≤ C := by unfold C; positivity
  have hE : Integrable E := original_real_frequency_moment_integrable b
  have hE₀ : 0 ≤ ∫ r, E r := integral_nonneg (fun r => mul_nonneg (abs_nonneg _)
    (leadingRealMultiplier b r).property.1)
  refine ⟨C*(∫ r, E r), mul_nonneg hC hE₀, ?_⟩
  intro q
  let H (r : ℝ) := r*Real.tanh (Real.pi*r)*(Polynomial.X*q).eval (leadingRealMultiplier b r : ℝ)
  let N := realPolynomialNorm q
  have hQ : Continuous fun s : ℝ => q.eval s := q.continuous
  have hA (r : ℝ) : |q.eval (leadingRealMultiplier b r : ℝ)| ≤ N :=
    le_csSup (isCompact_Icc.bddAbove_image hQ.abs.continuousOn)
      ⟨_,(leadingRealMultiplier b r).property,rfl⟩
  have hM : Measurable H := by
    have hTanh : Continuous Real.tanh := by
      have ht : Real.tanh = fun x : ℝ => Real.sinh x/Real.cosh x :=
        funext Real.tanh_eq_sinh_div_cosh
      rw [ht]
      exact Real.continuous_sinh.div Real.continuous_cosh (fun r => (Real.cosh_pos r).ne')
    have hCoth : Continuous (fun r : ℝ => r*Real.tanh (Real.pi*r)) :=
      continuous_id.mul (hTanh.comp (continuous_const.mul continuous_id))
    have hp : Continuous fun x : ℝ => (Polynomial.X*q).eval x := (Polynomial.X*q).continuous
    unfold H
    exact hCoth.measurable.mul
      (hp.measurable.comp (measurable_subtype_coe.comp (leading_real_multiplier_measurable b)))
  have hB (r : ℝ) : ‖H r‖ ≤ N*E r := by
    let s := leadingRealMultiplier b r
    unfold H
    rw [Real.norm_eq_abs,Polynomial.eval_mul,Polynomial.eval_X,abs_mul,abs_mul,abs_mul,
      abs_of_nonneg s.property.1]
    have h₁ : |r| * |Real.tanh (Real.pi*r)| ≤ |r| :=
      mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one _).le
    have h₂ : (s:ℝ)* |q.eval (s:ℝ)| ≤ (s:ℝ)*N := mul_le_mul_of_nonneg_left (hA r) s.property.1
    exact (mul_le_mul h₁ h₂
      (mul_nonneg s.property.1 (abs_nonneg _)) (abs_nonneg _)).trans_eq (by unfold E s; ring)
  have hG := hE.const_mul N
  have hI : Integrable H := hG.mono' hM.aestronglyMeasurable (ae_of_all _ hB)
  refine ⟨hI,?_⟩
  change |C*(∫ r, H r)| ≤ _
  rw [abs_mul,abs_of_nonneg hC,← Real.norm_eq_abs]
  calc
    _ ≤ C*∫ r, ‖H r‖ := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hC
    _ ≤ C*∫ r, N*E r := mul_le_mul_of_nonneg_left (integral_mono hI.norm hG hB) hC
    _ = _ := by rw [integral_const_mul]; ring

end WP.V5.Spectral.ActualTraceDeterministic
