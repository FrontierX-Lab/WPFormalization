import Papers.WP.Proof.HigherOrder.V5PolynomialRemainderCertificate.ScalarWeighted
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.FourRemainderMajorantDefinitions
import Papers.WP.Proof.HigherOrder.ShiftCoefficientBounds

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialRemainder
open WP.HigherOrder WP.V5.PolynomialCertificate.Completion WP.V5.Task2.HigherOrder.Remaining PowerSeries

lemma formalExp_coefficient (b : ℝ) (n : ℕ) : PowerSeries.coeff n (formalExp b)=b^n/(n.factorial : ℝ) := by
  simp only [formalExp,finiteExp,PowerSeries.coeff_mk,mul_pow,←map_pow,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
  simp_rw [mul_ite,mul_one,mul_zero,ite_div,zero_div]
  simp

lemma formalExp_positive (b : ℝ) (hb : 0 ≤ b) : psPositive (formalExp b) := by
  intro n
  rw [formalExp_coefficient]
  positivity

lemma formalExp_summable (b r : ℝ) (hb : 0 ≤ b) (hr : 0 ≤ r) (hbr : b*r<1) :
    scalarSummable (formalExp b) r := by
  apply (scalarSummable_iff _ r).2
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (formalExp_positive b hb n) (pow_nonneg hr n)) _
    (summable_geometric_of_lt_one (mul_nonneg hb hr) hbr)
  intro n
  rw [formalExp_coefficient,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr n)
  apply div_le_self (pow_nonneg hb n)
  exact_mod_cast Nat.factorial_pos n

lemma knownCoefficient_coefficient (C B : ℝ) (n : ℕ) : PowerSeries.coeff n (knownCoefficientMajorant C B)=C*B^n := by
  have hh := inverse_linear_pow_coeff B 1 n le_rfl
  simp only [pow_one,Nat.add_comm 1 n,Nat.add_sub_cancel,Nat.choose_self,Nat.cast_one,one_mul] at hh
  simpa only [knownCoefficientMajorant,PowerSeries.coeff_C_mul] using congrArg (fun x : ℝ => C*x) hh

lemma knownCoefficient_positive (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) : psPositive (knownCoefficientMajorant C B) := by
  intro n
  rw [knownCoefficient_coefficient]
  positivity

lemma knownAndExact_positive (Cex C B : ℝ) (hCex : 0 ≤ Cex) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    psPositive (knownAndExactMajorant Cex C B) := psPositive_add (psPositive_C Cex hCex) (knownCoefficient_positive C B hC hB)

lemma knownCoefficient_summable (C B r : ℝ) (hB : 0 ≤ B) (hr : 0 ≤ r) (hBr : B*r<1) :
    scalarSummable (knownCoefficientMajorant C B) r := by
  apply (scalarSummable_iff _ r).2
  simpa only [knownCoefficient_coefficient,mul_pow,mul_assoc] using
    (summable_geometric_of_lt_one (mul_nonneg hB hr) hBr).mul_left C

lemma knownCoefficient_mass (C B r : ℝ) (hB : 0 ≤ B) (hr : 0 ≤ r) (hBr : B*r<1) :
    scalarMass (knownCoefficientMajorant C B) r=C*(1-B*r)⁻¹ := by
  rw [scalarMass_eq]
  simp only [knownCoefficient_coefficient,mul_assoc,←mul_pow]
  rw [tsum_mul_left,tsum_geometric_of_lt_one (mul_nonneg hB hr) hBr]

lemma knownAndExact_summable (Cex C B r : ℝ) (hB : 0 ≤ B) (hr : 0 ≤ r) (hBr : B*r<1) :
    scalarSummable (knownAndExactMajorant Cex C B) r :=
  scalarSummable_add (scalarSummable_C Cex r) (knownCoefficient_summable C B r hB hr hBr)

lemma knownAndExact_mass (Cex C B r : ℝ) (hB : 0 ≤ B) (hr : 0 ≤ r) (hBr : B*r<1) :
    scalarMass (knownAndExactMajorant Cex C B) r=Cex+C*(1-B*r)⁻¹ := by
  rw [knownAndExactMajorant,scalarMass_add (scalarSummable_C Cex r) (knownCoefficient_summable C B r hB hr hBr),
    scalarMass_C,knownCoefficient_mass C B r hB hr hBr]

lemma knownAndExact_mass_le (Cex C B r : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) (hr : 0 ≤ r) (hBr : B*r ≤ 1/2) :
    scalarMass (knownAndExactMajorant Cex C B) r ≤ Cex+2*C := by
  rw [knownAndExact_mass Cex C B r hB hr (by linarith)]
  have hi : (1-B*r)⁻¹ ≤ (2 : ℝ) := (inv_le_comm₀ (by linarith : 0<1-B*r) (by norm_num : (0 : ℝ)<2)).2 (by norm_num; linarith)
  nlinarith

end WP.V5.PolynomialRemainder
