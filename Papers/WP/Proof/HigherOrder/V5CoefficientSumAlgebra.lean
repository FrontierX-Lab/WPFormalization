import Papers.WP.Proof.HigherOrder.V5ExponentialKernel

/-! Finite coefficientwise complex total-sum algebra, with every needed
summability premise explicit and with its unit-factor recovery proved. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma complex_coefficientSum_mul_left_hasSum (a : PowerSeries ℂ) (f : ℕ → PowerSeries ℂ) (n : ℕ)
    (hf : ∀ k : ℕ, k ≤ n → Summable (fun l : ℕ => PowerSeries.coeff k (f l))) :
    HasSum (fun l : ℕ => PowerSeries.coeff n (a * f l))
      (PowerSeries.coeff n (a * ComplexCanonical.coefficientSum f)) := by
  simp only [PowerSeries.coeff_mul, ComplexCanonical.coefficientSum, PowerSeries.coeff_mk]
  exact hasSum_sum (s := (Finset.HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ)))
    (fun ij hij => (hf ij.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega)).hasSum.mul_left
      (PowerSeries.coeff ij.1 a))

/-- Joint summability already implies summability before multiplication by an actual unit. -/
lemma coefficient_summable_of_unit_product (a : PowerSeries ℂ)
    (ha : PowerSeries.constantCoeff a ≠ 0) (f : ℕ → PowerSeries ℂ) (n : ℕ)
    (hf : ∀ k : ℕ, k ≤ n → Summable (fun l : ℕ => PowerSeries.coeff k (a * f l))) :
    ∀ k : ℕ, k ≤ n → Summable (fun l : ℕ => PowerSeries.coeff k (f l)) := by
  intro k hk
  have hh := complex_coefficientSum_mul_left_hasSum a⁻¹ (fun l => a * f l) k
    (fun i hi => hf i (hi.trans hk))
  have hid (l : ℕ) : a⁻¹ * (a * f l) = f l := by
    rw [← mul_assoc, PowerSeries.inv_mul_cancel _ ha, one_mul]
  simpa only [hid] using hh.summable

lemma coefficientSum_mul_left_of_unit_joint (a : PowerSeries ℂ)
    (ha : PowerSeries.constantCoeff a ≠ 0) (f : ℕ → PowerSeries ℂ) (n : ℕ)
    (hf : ∀ k : ℕ, k ≤ n → Summable (fun l : ℕ => PowerSeries.coeff k (a * f l))) :
    PowerSeries.coeff n (a * ComplexCanonical.coefficientSum f) =
      PowerSeries.coeff n (ComplexCanonical.coefficientSum (fun l => a * f l)) := by
  have hh := complex_coefficientSum_mul_left_hasSum a f n
    (coefficient_summable_of_unit_product a ha f n hf)
  simpa only [ComplexCanonical.coefficientSum, PowerSeries.coeff_mk] using hh.tsum_eq.symm

#print axioms coefficientSum_mul_left_of_unit_joint

end WP.HigherOrder.V5
