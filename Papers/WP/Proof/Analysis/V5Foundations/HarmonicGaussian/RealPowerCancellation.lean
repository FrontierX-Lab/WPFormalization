import Papers.WP.Proof.Analysis.V5Foundations.HarmonicGaussian.SecondPowerRemainder
/-! The real part of the linear perturbation is fourth order; the remaining
finite power error is quadratic in the full complex perturbation. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsHarmonicGaussianProof
open WP.Analysis

lemma real_power_cancellation (x:ℂ) (y R:ℝ) (hy0:0≤y) (hR:0≤R)
    (hx:‖x‖≤R) (hy:y≤R) (n:ℕ) :
    |(x^(n+2)).re-y^(n+2)|≤
      ((n+2:ℕ):ℝ)^2*R^n*‖x-(y:ℂ)‖^2+
        ((n+2:ℕ):ℝ)*R^(n+1)*|x.re-y| := by
  let rem : ℂ := x^(n+2)-(y:ℂ)^(n+2)-((n+2:ℕ):ℂ)*(y:ℂ)^(n+1)*(x-y)
  have hrem := power_second_remainder_radius x (y:ℂ) R hR hx
    (by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy0] using hy) n
  have hre : rem.re=(x^(n+2)).re-y^(n+2)-((n+2:ℕ):ℝ)*y^(n+1)*(x.re-y) := by
    have hc : ((n+2:ℕ):ℂ)*(y:ℂ)^(n+1)=(((n+2:ℕ):ℝ)*y^(n+1):ℝ) := by push_cast;rfl
    dsimp [rem]
    rw [hc,← Complex.ofReal_pow]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have heq : (x^(n+2)).re-y^(n+2)=rem.re+((n+2:ℕ):ℝ)*y^(n+1)*(x.re-y) := by rw [hre];ring
  rw [heq]
  calc
    _≤|rem.re|+|((n+2:ℕ):ℝ)*y^(n+1)*(x.re-y)| := abs_add_le _ _
    _≤‖rem‖+((n+2:ℕ):ℝ)*y^(n+1)*|x.re-y| := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤((n+2:ℕ):ℝ)*y^(n+1))]
      exact add_le_add (Complex.abs_re_le_norm _) le_rfl
    _≤_ := add_le_add hrem (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy _) (by positivity)) (abs_nonneg _))

end WP.V5.FoundationsHarmonicGaussianProof
