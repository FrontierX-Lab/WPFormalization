import Papers.WP.Proof.HigherOrder.V5PolynomialCertificate.ForEveryScale
import Papers.WP.Proof.HigherOrder.V5PolynomialCertificate.ExactRatio
import Papers.WP.Proof.HigherOrder.V5GevreyLossDomination

/-! Exact positive unit-series loss tails, independent of any auxiliary
seven-variable solution. Only the general finite loss-pair inequality is reused. -/
set_option maxHeartbeats 3000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open WP.HigherOrder WP.HigherOrder.V5 WP.HigherOrder.ComplexCanonical
open WP.V5.Task2.HigherOrder.Remaining PowerSeries

theorem geometric_inverse_nonnegative (Q : WP.HigherOrder.Series)
    (hQ0 : constantCoeff Q = 0) (hQ : ∀ n, 0 ≤ PowerSeries.coeff n Q) :
    ∀ n, 0 ≤ PowerSeries.coeff n ((1-Q)⁻¹) := by
  have hunit : constantCoeff (1+Q) = 1 := by simp [hQ0]
  have hnon : ∀ n, 0 ≤ PowerSeries.coeff n (1+Q) := by
    intro n
    rw [map_add, PowerSeries.coeff_one]
    split_ifs <;> linarith [hQ n]
  have h := inverseUnitMajorant_nonneg (1+Q) hunit hnon
  have heq : (2 : WP.HigherOrder.Series)-(1+Q) = 1-Q := by ring
  simpa only [inverseUnitMajorant, heq] using h

theorem geometric_loss_tail_equation (Q : WP.HigherOrder.Series)
    (hQ0 : constantCoeff Q = 0) :
    Q^2*(1-Q)⁻¹ = Q^2+Q*(Q^2*(1-Q)⁻¹) ∧
      Q+Q^2*(1-Q)⁻¹ = Q*(1-Q)⁻¹ := by
  have hinv : (1-Q)*(1-Q)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [hQ0])
  constructor
  · linear_combination Q^2*hinv
  · linear_combination -Q*hinv

theorem exact_finite_loss_tail_bound (L N : ℕ) (hL : L=1 ∨ L=2)
    (B b : ℝ) (hB : 0 ≤ B) (hb : 2*B ≤ b)
    (c g e : WP.HigherOrder.Series)
    (hc : ∀ n, 0 ≤ PowerSeries.coeff n c) (hg : ∀ n, 0 ≤ PowerSeries.coeff n g)
    (he : ∀ n, 0 ≤ PowerSeries.coeff n e)
    (hc0 : PowerSeries.coeff 0 c = 1) (hg0 : PowerSeries.coeff 0 g = 1) :
    PowerSeries.coeff N (finiteLossSeries L N B c g e) ≤
      PowerSeries.coeff N (e * (coefficientLoss b c g)^L * (1-coefficientLoss b c g)⁻¹) := by
  have hb0 : 0 ≤ b := by linarith
  let Q := coefficientLoss b c g
  have hQ0 : constantCoeff Q = 0 := by simp [Q, coefficientLoss]
  have hQ : ∀ n, 0 ≤ PowerSeries.coeff n Q := by
    have h := coefficient_nonnegative_C_X_mul b hb0 (c^2*g^2)
      (coeff_mul_nonneg (coeff_pow_nonneg hc 2) (coeff_pow_nonneg hg 2))
    simpa only [Q, coefficientLoss, mul_assoc] using h
  have hR := geometric_inverse_nonnegative Q hQ0 hQ
  have hZ : ∀ n, 0 ≤ PowerSeries.coeff n (Q^2*(1-Q)⁻¹) :=
    coeff_mul_nonneg (coeff_pow_nonneg hQ 2) hR
  have hzeq := geometric_loss_tail_equation Q hQ0
  have hi := unit_finite_loss_coeff_le_power_tail L N B b hB hb c g e e
    hc hg he hc0 hg0 (fun _ => le_rfl)
  have heq : PowerSeries.C b*PowerSeries.X*(c^2*g^2) = Q := by
    dsimp [Q, coefficientLoss]
    ring
  rw [heq] at hi
  rcases hL with rfl | rfl
  · have htail : ∀ n, 0 ≤ PowerSeries.coeff n
        (∑ r ∈ Finset.range (N+1), if 1 ≤ r then Q^r else 0) := by
      intro n
      rw [map_sum]
      apply Finset.sum_nonneg
      intro r hr
      split_ifs
      · exact coeff_pow_nonneg hQ r n
      · simp
    have hh := coeff_mul_mono he htail (fun _ => le_rfl)
      (lossPowerTail_one_coeff_le Q (Q^2*(1-Q)⁻¹) hQ hZ hzeq.1 N) N
    apply (hi.trans hh).trans_eq
    rw [hzeq.2, pow_one, mul_assoc]
  · have hh := lossPartial_mul_coeff_le Q (Q^2*(1-Q)⁻¹) e hQ hZ hzeq.1 he N N
    apply (hi.trans hh).trans_eq
    congr 1
    dsimp only [Q]
    ring

end WP.V5.PolynomialCertificate.Completion
