import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryOffspringFugacity
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedCoefficients

/-! The original subcritical child partition is the tilted generating
series of the actual critical marked offspring weights. -/

noncomputable section
set_option autoImplicit false

open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open VertexRoot CyclicReroot

private theorem normalized_offspring_weight (k e : ℕ) :
    ordinaryMarkedOffspringWeight (k, e) =
      ((ENNReal.ofReal xiCrit) ^ e * (ENNReal.ofReal ordinaryQ) ^ k) *
        rawBlobCoefficient e (k + 1) / ENNReal.ofReal ordinaryQ := by
  have hX := CoefficientRoot.criticalXi_native_pos
  have hQ := NativeQ.ordinaryQ_pos
  rw [ordinaryMarkedOffspringWeight_eq_color_coefficient,
    show (((k + 1 : ℕ) : ℤ) - 2) = (k : ℤ) - 1 by omega,
    zpow_sub₀ hQ.ne', zpow_natCast, zpow_one,
    ENNReal.ofReal_mul (pow_nonneg hX.le _), ENNReal.ofReal_pow hX.le,
    ENNReal.ofReal_div_of_pos hQ, ENNReal.ofReal_pow hQ.le]
  simp only [div_eq_mul_inv]
  ac_rfl

private theorem regroup_tilt_factors (A B C D M N : ℝ≥0∞) :
    ((A * B) * M * N) * (C * A⁻¹) * (D * B⁻¹) =
      ((A * A⁻¹) * (B * B⁻¹)) * (C * D * M * N) := by ac_rfl

private theorem tilt_normalized_offspring_weight (u v : ℝ≥0∞) (k e : ℕ) :
    ordinaryMarkedOffspringWeight (k, e) * (u / ENNReal.ofReal xiCrit) ^ e *
      (v / ENNReal.ofReal ordinaryQ) ^ k =
    (u ^ e * v ^ k) * rawBlobCoefficient e (k + 1) / ENNReal.ofReal ordinaryQ := by
  let X := ENNReal.ofReal xiCrit
  let Q := ENNReal.ofReal ordinaryQ
  have hX0 : X ≠ 0 := (ENNReal.ofReal_pos.mpr CoefficientRoot.criticalXi_native_pos).ne'
  have hQ0 : Q ≠ 0 := (ENNReal.ofReal_pos.mpr NativeQ.ordinaryQ_pos).ne'
  have hXt : X ≠ ∞ := ENNReal.ofReal_ne_top
  have hQt : Q ≠ ∞ := ENNReal.ofReal_ne_top
  let B := rawBlobCoefficient e (k + 1)
  rw [normalized_offspring_weight]
  change ((X ^ e * Q ^ k) * B / Q) * (u / X) ^ e * (v / Q) ^ k =
    (u ^ e * v ^ k) * B / Q
  simp only [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow]
  calc
    _ = ((X ^ e * (X ^ e)⁻¹) * (Q ^ k * (Q ^ k)⁻¹)) *
        (u ^ e * v ^ k * B * Q⁻¹) := regroup_tilt_factors _ _ _ _ _ _
    _ = _ := by
      rw [ENNReal.mul_inv_cancel (pow_ne_zero _ hX0) (ENNReal.pow_ne_top hXt),
        ENNReal.mul_inv_cancel (pow_ne_zero _ hQ0) (ENNReal.pow_ne_top hQt), one_mul, one_mul]

/-- The normalized original half-type mass solves the literal equation
for the actual joint law of arity and red mark at a single black vertex. -/
theorem ordinaryHalfPartition_tilted_marked_offspring (u : ℝ≥0∞) :
    ordinaryHalfPartition u / ENNReal.ofReal ordinaryQ =
      ∑' k : ℕ, ∑' e : ℕ, ordinaryMarkedOffspringWeight (k, e) *
        (u / ENNReal.ofReal xiCrit) ^ e *
          (ordinaryHalfPartition u / ENNReal.ofReal ordinaryQ) ^ k := by
  conv_lhs =>
    rw [ordinaryHalfPartition_eq_offspring_fugacity]
    simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro k
  apply tsum_congr
  intro e
  exact (tilt_normalized_offspring_weight u (ordinaryHalfPartition u) k e).symm

end WP.V5.Brownian.BC.OrdinaryOffspring
