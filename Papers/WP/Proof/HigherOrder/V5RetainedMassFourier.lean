import Papers.WP.Proof.Analysis.PositiveSeriesCharacteristic

set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5

lemma retained_mass_fourier_proved (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) (hs : HasSum p 1)
    (θ : ℝ) :
    ‖∑' j : ℕ, (p j:ℂ)*Complex.exp (((j:ℝ)*θ:ℝ)*Complex.I)‖^2 ≤
      1-2*p 0*p 1*(1-Real.cos θ) := by
  let z : ℂ := Complex.exp ((θ : ℂ)*Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hpow (j : ℕ) : z^j = Complex.exp ((((j : ℝ)*θ : ℝ) : ℂ)*Complex.I) := by
    rw [←Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsum : Summable (fun j : ℕ => (p j : ℂ)*z^j) := by
    apply hs.summable.of_norm_bounded
    intro j
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp j),
      norm_pow, hz, one_pow, mul_one]
    exact le_rfl
  have hr : HasSum (fun j : ℕ => p j*(1 : ℝ)^j) 1 := by simpa only [one_pow,mul_one] using hs
  have he := PositiveConvolution.positive_series_character_deficit p 1 zero_le_one hp z
    (∑' j : ℕ, (p j : ℂ)*z^j) 1 hz hsum.hasSum hr
  have hre : z.re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
  simpa only [hpow, one_pow, hre] using he

end WP.HigherOrder.V5
