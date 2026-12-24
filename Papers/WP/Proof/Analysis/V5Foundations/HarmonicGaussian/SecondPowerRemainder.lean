import Papers.WP.Proof.Analysis.HarmonicDamped
/-! An ordinary second-order finite power remainder retaining its full radius
factor, for the real cancellation in the actual harmonic characteristic. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsHarmonicGaussianProof
open WP.Analysis

lemma power_second_remainder_radius (x y:ℂ) (R:ℝ) (hR:0≤R)
    (hx:‖x‖≤R) (hy:‖y‖≤R) (n:ℕ) :
    ‖x^(n+2)-y^(n+2)-((n+2:ℕ):ℂ)*y^(n+1)*(x-y)‖≤
      ((n+2:ℕ):ℝ)^2*R^n*‖x-y‖^2 := by
  induction n with
  | zero =>
    have he : x^2-y^2-(2:ℂ)*y*(x-y)=(x-y)^2 := by ring
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,zero_add,pow_one,pow_zero,he,norm_pow,mul_one]
    nlinarith [sq_nonneg ‖x-y‖]
  | succ n ih =>
    have he : x^(n+1+2)-y^(n+1+2)-((n+1+2:ℕ):ℂ)*y^(n+1+1)*(x-y)=
        x*(x^(n+2)-y^(n+2)-((n+2:ℕ):ℂ)*y^(n+1)*(x-y))+
          ((n+2:ℕ):ℂ)*y^(n+1)*(x-y)^2 := by
      push_cast
      ring
    rw [he]
    calc
      _≤‖x*(x^(n+2)-y^(n+2)-((n+2:ℕ):ℂ)*y^(n+1)*(x-y))‖+
          ‖((n+2:ℕ):ℂ)*y^(n+1)*(x-y)^2‖ := norm_add_le _ _
      _≤R*(((n+2:ℕ):ℝ)^2*R^n*‖x-y‖^2)+
          ((n+2:ℕ):ℝ)*R^(n+1)*‖x-y‖^2 := by
        simp only [norm_mul,norm_pow,Complex.norm_natCast]
        exact add_le_add (mul_le_mul hx ih (norm_nonneg _) hR)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hy _) (by positivity)) (sq_nonneg _))
      _≤((n+1+2:ℕ):ℝ)^2*R^(n+1)*‖x-y‖^2 := by
        have hcoef : ((n+2:ℕ):ℝ)^2+(n+2:ℕ)≤((n+1+2:ℕ):ℝ)^2 := by push_cast;nlinarith
        have hh := mul_le_mul_of_nonneg_right hcoef (show 0≤R^(n+1)*‖x-y‖^2 by positivity)
        convert hh using 1 <;> push_cast <;> ring

end WP.V5.FoundationsHarmonicGaussianProof
