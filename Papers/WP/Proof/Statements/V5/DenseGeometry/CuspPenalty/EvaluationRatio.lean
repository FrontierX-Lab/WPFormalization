import Mathlib

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry.EvaluationBridge

/-- Elementary conversion of a genuine Cauchy numerator bound and a genuine
same-parent standardized mass lower bound. No coefficient or law is postulated. -/
theorem coefficient_ratio_bound (A V b F x sigma c B N : ℝ) (n : ℕ)
    (hn : 1 ≤ n) (hx : 0 < x) (hb : 0 < b) (hF : 0 < F) (hc : 0 < c)
    (hB : 0 < B) (hN : 0 ≤ N) (hV : 0 ≤ V)
    (hA : A*x^n ≤ V) (hparent : c ≤ sigma*(b*x^(n-1)/F)) :
    N/B*A/b ≤ c⁻¹*(N*sigma/(B*x)*V/F) := by
  have hq : 0 < b*x^(n-1) := mul_pos hb (pow_pos hx _)
  have hparent' : c*F ≤ sigma*(b*x^(n-1)) := by
    apply (le_div_iff₀ hF).mp
    simpa only [mul_div_assoc] using hparent
  have hinv : 1/(b*x^(n-1)) ≤ sigma/(c*F) := by
    apply (div_le_div_iff₀ hq (mul_pos hc hF)).mpr
    simpa only [one_mul] using hparent'
  have hxn : x^n = x*x^(n-1) := by
    calc
      _ = x^((n-1)+1) := by congr 1;omega
      _ = _ := by rw [pow_succ];ring
  calc
    _ = N/(B*x)*((A*x^n)/(b*x^(n-1))) := by
      rw [hxn]
      field_simp
      <;> ring
    _ ≤ N/(B*x)*(V/(b*x^(n-1))) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hA hq.le) (by positivity)
    _ ≤ N/(B*x)*(V*(sigma/(c*F))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hinv hV
    _ = _ := by ring

end WP.V5.DenseGeometry.EvaluationBridge
