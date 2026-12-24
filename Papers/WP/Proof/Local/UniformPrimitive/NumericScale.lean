import Papers.WP.Proof.Local.T0.ClassicalFuchsian

/-! The thin scale is an explicit NUMERIC formula with mu as a parameter.
No admitted existence theorem occurs in a definition. -/
noncomputable section
open Set Metric
open scoped UpperHalfPlane
namespace WP.V5.Local.UniformPrimitiveProof

/-- The same explicit scale is chosen before varying the subgroup. -/
def thinScale (mu R : ℝ) : ℝ :=
  min mu (Real.arsinh (Real.exp (-R) * Real.sinh mu)) / 2

lemma thinScale_pos (mu : ℝ) (hmu : 0 < mu) (R : ℝ) : 0 < thinScale mu R := by
  unfold thinScale
  exact div_pos (lt_min hmu
    (Real.arsinh_pos_iff.mpr (mul_pos (Real.exp_pos _)
      (Real.sinh_pos_iff.mpr hmu)))) (by norm_num)

lemma thinScale_lt_margulis (mu : ℝ) (hmu : 0 < mu) (R : ℝ) : thinScale mu R < mu := by
  have hmin : 0 < min mu
      (Real.arsinh (Real.exp (-R) * Real.sinh mu)) := by
    have := thinScale_pos mu hmu R
    unfold thinScale at this
    linarith
  exact (half_lt_self hmin).trans_le (min_le_left _ _)

lemma exp_mul_sinh_thinScale_lt (mu : ℝ) (hmu : 0 < mu) (R : ℝ) :
    Real.exp R * Real.sinh (thinScale mu R) < Real.sinh mu := by
  have hd : thinScale mu R <
      Real.arsinh (Real.exp (-R) * Real.sinh mu) := by
    have hmin : 0 < min mu
        (Real.arsinh (Real.exp (-R) * Real.sinh mu)) := by
      have := thinScale_pos mu hmu R
      unfold thinScale at this
      linarith
    exact (half_lt_self hmin).trans_le (min_le_right _ _)
  have hs := mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr hd) (Real.exp_pos R)
  rwa [Real.sinh_arsinh, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_mul] at hs


end WP.V5.Local.UniformPrimitiveProof
