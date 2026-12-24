import Papers.WP.Proof.Analysis.Painleve.Borel.NativeBorelCoefficients

/-! Exact straight-segment monomial integrals for the actual Borel
convolution, with the factorial weights used in the canonical recursion. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open MeasureTheory

lemma integral_beta_monomial (j k : ℕ) :
    (∫ t : ℝ in (0)..1, (t:ℂ)^j*(1-(t:ℂ))^k) =
      (j.factorial:ℂ)*k.factorial/(j+k+1).factorial := by
  have he := Complex.betaIntegral_eq_Gamma_mul_div ((j:ℂ)+1) ((k:ℂ)+1)
    (by simp; positivity) (by simp; positivity)
  have hsum : (j:ℂ)+1+((k:ℂ)+1) = ((j+k+1:ℕ):ℂ)+1 := by push_cast; ring
  rw [hsum, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial] at he
  simpa only [Complex.betaIntegral, add_sub_cancel_right, Complex.cpow_natCast] using he

lemma integral_betaWeight (n j : ℕ) (hj : j ≤ n) :
    (∫ t : ℝ in (0)..1, (t:ℂ)^j*(1-(t:ℂ))^(n-j)) =
      (betaWeight n j : ℂ) := by
  rw [integral_beta_monomial, Nat.add_sub_of_le hj]
  push_cast [betaWeight]
  rfl

end WP.Analysis.PainleveBorel
