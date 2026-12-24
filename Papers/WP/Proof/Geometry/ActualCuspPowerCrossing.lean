import Papers.WP.Proof.Geometry.ActualCuspMatrixCrossRatio

/-! A proper power forces a crossing on the geodesic to its image pole.
The growing lower-left entry follows directly from the determinant-one
recurrence. This handles both hyperbolic and parabolic powers. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps

open Set
open scoped MatrixGroups

private theorem lower_left_recurrence (B : SL(2, ℝ)) (n : ℕ) :
    (B ^ (n + 2)) 1 0 =
      Matrix.trace B.val * (B ^ (n + 1)) 1 0 - (B ^ n) 1 0 := by
  have hd := B.property
  rw [Matrix.det_fin_two] at hd
  rw [pow_succ, pow_succ]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Matrix.trace_fin_two,
    Fin.sum_univ_two]
  linear_combination -(B ^ n) 1 0 * hd

private theorem grows_next {a b T : ℝ} (hT : 2 ≤ |T|) (h : |a| < |b|) :
    |b| < |T * b - a| := by
  have ht := mul_le_mul_of_nonneg_right hT (abs_nonneg b)
  have htr := abs_add_le (T * b - a) a
  rw [sub_add_cancel, abs_mul] at htr
  linarith

theorem power_lower_left_strict (B : SL(2, ℝ)) (hT : 2 ≤ |Matrix.trace B.val|)
    (hc : B 1 0 ≠ 0) : StrictMono fun n : ℕ => |(B ^ n) 1 0| := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero => simpa using abs_pos.mpr hc
  | succ n ih =>
    change |(B ^ (n + 1)) 1 0| < |(B ^ (n + 2)) 1 0|
    rw [lower_left_recurrence]
    exact grows_next hT ih

theorem upper_powers_upper (B : SL(2, ℝ)) (h : B 1 0 = 0) (n : ℕ) : (B ^ n) 1 0 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      ih, h, zero_mul, mul_zero, add_zero]

/-- At the image pole of B^m, the crossing product for B is exactly
one minus the square of the ratio of the lower-left coefficients. -/
theorem power_crosses_return_pole (B : SL(2, ℝ)) (hT : 2 ≤ |Matrix.trace B.val|)
    (m : ℕ) (hm : 2 ≤ m) (hc : (B ^ m) 1 0 ≠ 0) :
    realCuspProduct (B ^ m) B ∈ Ioo (0 : ℝ) 1 := by
  have hb : B 1 0 ≠ 0 := fun hz => hc (upper_powers_upper B hz m)
  have hlt := power_lower_left_strict B hT hb (show 1 < m by omega)
  change |(B ^ 1) 1 0| < |(B ^ m) 1 0| at hlt
  rw [pow_one] at hlt
  have hsq : (B 1 0) ^ 2 < ((B ^ m) 1 0) ^ 2 := sq_lt_sq.mpr hlt
  have he := realCuspProduct_right (B ^ m) B hc
  have hcomm : (B ^ m)⁻¹ * B * B ^ m = B := by
    rw [mul_assoc, (Commute.self_pow B m).eq, inv_mul_cancel_left]
  rw [hcomm, ← sq] at he
  constructor
  · apply pos_of_mul_pos_left _ (sq_nonneg ((B ^ m) 1 0))
    linarith
  · exact sub_pos.mp (pos_of_mul_pos_left
      (he.symm ▸ sq_pos_of_ne_zero hb) (sq_nonneg _))

end WP.Geometry.HyperbolicGaps
