import Papers.WP.Proof.Analysis.ComplexGevreyTwoPointwise
import Papers.WP.Proof.Analysis.GevreyOnePointwise

/-! Multiplication of the same complex Gaussian source approximation by the
same real Poisson normalizer retains single-factorial truncation bounds. -/
noncomputable section
namespace WP.Analysis.V5
lemma complex_mul_value_gevrey_one_truncation_error (f g:WP.HigherOrder.Series)(C B:ℝ)
    (hC:0≤C)(hB:0<B)
    (hf:∀n,|PowerSeries.coeff n f|≤C*B^n*(n.factorial:ℝ))
    (hg:∀n,|PowerSeries.coeff n g|≤C*B^n*(n.factorial:ℝ))
    (K:ℕ)(h:ℝ)(hh:0<h)(hw:4*B*((K:ℝ)+1)≤h)
    (x:ℂ) (y E F M:ℝ)(hx:‖x-(inversePowerTruncation f K h:ℂ)‖≤E)
    (hy:|y-inversePowerTruncation g K h|≤F)(hyM:|y|≤M):
    ‖x*(y:ℂ)-(inversePowerTruncation (f*g) K h:ℂ)‖≤M*E+2*C*F+
      8*C^2*(2*B*(Real.exp 1))^(K+1)*((K+1).factorial:ℝ)/h^(K+1):=by
  have hP:|inversePowerTruncation f K h|≤2*C:=
    inversePowerTruncation_abs_bound f C B hC hB hf K h hh (by nlinarith[Nat.cast_nonneg (α:=ℝ) K])
  exact complex_mul_real_approximation_error x y (inversePowerTruncation f K h)
    (inversePowerTruncation g K h) (inversePowerTruncation (f*g) K h) E F
    (8*C^2*(2*B*(Real.exp 1))^(K+1)*((K+1).factorial:ℝ)/h^(K+1)) (2*C) M hx hy hP hyM
    (truncatedSeriesPolynomial_mul_real_remainder f g C B hC hB hf hg K h hh hw)

end WP.Analysis.V5
