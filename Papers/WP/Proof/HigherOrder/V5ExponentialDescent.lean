import Papers.WP.Proof.HigherOrder.V5ExponentialLinearKernel
import Papers.WP.Proof.HigherOrder.ComplexInverseMajorant

/-! The actual p=1 descent, with its true inverse-cusp recursion and h+1 shift. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma single_weight_unit_inverse_bound (f : PowerSeries ℂ) (c : WP.HigherOrder.Series)
    (S : ℝ) (hS : 0 ≤ S) (hf0 : PowerSeries.constantCoeff f = 1)
    (hc0 : PowerSeries.constantCoeff c = 1) (hc : ∀ i, 0 ≤ PowerSeries.coeff i c) (N : ℕ)
    (hf : ∀ i : ℕ, i ≤ N → ‖PowerSeries.coeff i f‖ ≤ S ^ i * PowerSeries.coeff i c) :
    ‖PowerSeries.coeff N f⁻¹‖ ≤ S ^ N * PowerSeries.coeff N (ComplexCanonical.inverseUnitMajorant c) := by
  have hsqrt (i : ℕ) : Real.sqrt S ^ (2 * i) = S ^ i := by rw [pow_mul, Real.sq_sqrt hS]
  simpa only [hsqrt] using ComplexCanonical.scaled_coeff_unit_inverse_bound f c (Real.sqrt S)
    (Real.sqrt_nonneg S) hf0 hc0 hc N (by simpa only [hsqrt] using hf)

lemma actual_descendGenus_one_single_weight (cusps : ℕ → PowerSeries ℂ) (next : PowerSeries ℂ)
    (H C : WP.HigherOrder.Series) (S : ℝ) (N : ℕ) (hS : (N : ℝ) ≤ S)
    (hH : ∀ i, 0 ≤ PowerSeries.coeff i H) (hC : ∀ i, 0 ≤ PowerSeries.coeff i C)
    (hC0 : PowerSeries.constantCoeff C = 1) (hc0 : PowerSeries.constantCoeff (cusps 1) = 1)
    (hnext : ∀ i : ℕ, i ≤ N → ‖PowerSeries.coeff i next‖ ≤ S ^ i * PowerSeries.coeff i H)
    (hcusps1 : ∀ i : ℕ, i ≤ N → ‖PowerSeries.coeff i (cusps 1)‖ ≤ S ^ i * PowerSeries.coeff i C)
    (hcusps3 : ∀ i : ℕ, i ≤ N → ‖PowerSeries.coeff i (cusps 3)‖ ≤ S ^ i * PowerSeries.coeff i C) :
    ‖PowerSeries.coeff N (ComplexCanonical.descendGenus cusps next 1)‖ ≤
      S ^ N * PowerSeries.coeff N ((PowerSeries.exp ℝ) * H * C * ComplexCanonical.inverseUnitMajorant C) := by
  have hS0 : 0 ≤ S := (Nat.cast_nonneg N).trans hS
  have hshift (n : ℕ) (hn : n ≤ N) :
      ‖PowerSeries.coeff n (ComplexCanonical.complexityShift (-1) next)‖ ≤
        S ^ n * PowerSeries.coeff n ((PowerSeries.exp ℝ) * H) := by
    have hb := complex_shift_single_weight_degree_majorant (-1) S 1 next H n N hn (by norm_num)
      hS (by norm_num) hH (by intro i hi; simpa only [mul_one] using hnext i (hi.trans hn))
    simpa only [mul_one] using hb
  have hInv (n : ℕ) (hn : n ≤ N) :
      ‖PowerSeries.coeff n ((cusps 1)⁻¹)‖ ≤ S ^ n * PowerSeries.coeff n (ComplexCanonical.inverseUnitMajorant C) :=
    single_weight_unit_inverse_bound _ _ S hS0 hc0 hC0 hC n (fun i hi => hcusps1 i (hi.trans hn))
  have hEH := coeff_mul_nonneg exp_coeff_nonneg hH
  have hW := ComplexCanonical.inverseUnitMajorant_nonneg C hC0 hC
  have hp := single_weight_coeff_mul_bound
    (ComplexCanonical.complexityShift (-1) next * cusps 3) ((cusps 1)⁻¹)
    ((PowerSeries.exp ℝ) * H * C) (ComplexCanonical.inverseUnitMajorant C) S hS0 N
    (coeff_mul_nonneg hEH hC) hW (by
      intro n hn
      exact single_weight_coeff_mul_bound _ _ ((PowerSeries.exp ℝ) * H) C S hS0 n hEH hC
        (fun i hi => hshift i (hi.trans hn)) (fun i hi => hcusps3 i (hi.trans hn))) hInv
  exact hp

#print axioms single_weight_unit_inverse_bound
#print axioms actual_descendGenus_one_single_weight

end WP.HigherOrder.V5
