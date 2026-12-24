import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedGaussianCharacter
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRedIncomingMass
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualRedIncomingPartitionDerivative

/-! The original one-red mark mean is the derivative of the true angle-zero
partition series at its actual quarter-scale argument. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CoefficientRoot

/-- The real mean uses precisely the native red atoms, keeping the original
angular weights and the original critical half-type normalization. -/
theorem actualBCMarkedRedMean_eq_sum_red_weight :
    actualBCMarkedRedMean = ∑' k : ℕ, (ordinaryMarkedOffspringWeight (k, 1)).toReal := by
  have hMeas : Measurable (fun m : ℕ × ℕ => (m.2 : ℝ)) := measurable_of_countable _
  rw [actualBCMarkedRedMean, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun m : ℕ × ℕ => Nat.cast_nonneg m.2) hMeas.aestronglyMeasurable,
    actualBCMarkedOffspring, lintegral_sum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul, lintegral_dirac,
    ENNReal.ofReal_natCast]
  rw [ENNReal.tsum_prod']
  have hOne (k : ℕ) : (∑' e : ℕ, ordinaryMarkedOffspringWeight (k, e) * (e : ℝ≥0∞)) =
      ordinaryMarkedOffspringWeight (k, 1) := by
    rw [tsum_eq_single 1]
    · simp
    · intro e he
      cases e with
      | zero => simp
      | succ e =>
        rw [ordinaryMarkedOffspringWeight_eq_zero_of_two_le k (e + 1) (by omega), zero_mul]
  simp_rw [hOne]
  exact ENNReal.tsum_toReal_eq (fun k => ordinaryMarkedOffspringWeight_ne_top k 1)

private theorem red_weight_toReal (k : ℕ) :
    (ordinaryMarkedOffspringWeight (k, 1)).toReal =
      (xiCrit / ordinaryQ) * ((k + 1 : ℕ) : ℝ) * (ordinaryQ / 4) ^ k *
        (treeCoefficient (k + 1) 0).toReal := by
  have hq := P0AuthorRebase.ordinaryQ_pos
  rw [ordinaryMarkedOffspringWeight_red_eq_redIncoming, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg criticalXi_native_pos.le (zpow_nonneg hq.le _)),
    ENNReal.toReal_mul, ENNReal.toReal_pow]
  norm_num only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [show (((k + 1 : ℕ) : ℤ) - 2) = (k : ℤ) - 1 by omega,
    zpow_sub₀ hq.ne', zpow_natCast, zpow_one]
  simp only [div_eq_mul_inv, one_mul]
  ring

/-- The actual red-leaf mean is the original Budd–Curien expression in
Bessel values at the full and half first-zero parameters. -/
theorem actualBCMarkedRedMean_eq_bessel :
    actualBCMarkedRedMean = J1 WP.firstJ₀Zero /
      (2 * J1 (WP.firstJ₀Zero / 2) * J0 (WP.firstJ₀Zero / 2)) := by
  rw [actualBCMarkedRedMean_eq_sum_red_weight]
  have hShift : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (ordinaryQ / 4) ^ k *
      (treeCoefficient (k + 1) 0).toReal) = (J0 (WP.firstJ₀Zero / 2))⁻¹ := by
    let f (n : ℕ) : ℝ := (n : ℝ) * (ordinaryQ / 4) ^ (n - 1) * (treeCoefficient n 0).toReal
    have h : Summable f := actualRedIncoming_partition_derivative_summable
    have hEq := actualRedIncoming_partition_derivative
    change (∑' n : ℕ, f n) = _ at hEq
    rw [h.tsum_eq_zero_add] at hEq
    simpa only [f, Nat.cast_zero, zero_mul, zero_add, Nat.add_sub_cancel] using hEq
  calc
    _ = (xiCrit / ordinaryQ) * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) *
        (ordinaryQ / 4) ^ k * (treeCoefficient (k + 1) 0).toReal) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      rw [red_weight_toReal]
      ring
    _ = _ := by
      rw [hShift, ordinaryQ, Fcrit, ite_eq_right (half_pos Real.pi_pos).ne']
      rw [show WP.firstJ₀Zero * (Real.pi / 2) / Real.pi = WP.firstJ₀Zero / 2 by field_simp]
      unfold xiCrit
      have hJ : 0 < J1 (WP.firstJ₀Zero / 2) :=
        AnalyticClosure.actual_J1_pos_to_firstZero _
          ⟨half_pos WP.firstJ0Zero_pos, (half_lt_self WP.firstJ0Zero_pos).le⟩
      have hHalf : 0 < J0 (WP.firstJ₀Zero / 2) := by
        have hArg : (Real.pi / 2) ∈ Ico 0 Real.pi :=
          ⟨(half_pos Real.pi_pos).le, half_lt_self Real.pi_pos⟩
        have hH := criticalH_native_pos _ hArg
        simpa [H, show WP.firstJ₀Zero * (Real.pi / 2) / Real.pi =
          WP.firstJ₀Zero / 2 by field_simp] using hH
      field_simp [WP.firstJ0Zero_pos.ne', Real.pi_ne_zero, hJ.ne', hHalf.ne']

end WP.V5.Brownian.BC.OrdinaryOffspring
