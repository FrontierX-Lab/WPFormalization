import Papers.WP.Proof.Statements.Coefficients

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

/-- A local comparison for the ratios of consecutive partial sums. -/
theorem ratio_step {e f x y b B C : ℝ} (hb : 0 < b)
    (he : x ≤ e) (hef : e ≤ f)
    (hx : 0 ≤ x) (hX : x < 1) (hY : y < 1)
    (hr : y * (1 - x + f) = f)
    (hC : C * (1 - x) = B) (hc : C ≤ b)
    (hinc : 0 < B - 4 → b * (f - e) ≤ 4)
    (hbase : 0 < B → b * (e - x) * (1 - x) ≤ 4 * x) :
    y ≤ f ∧ (B - 4) / (1 - y) ≤ C ∧
      (0 < B - 4 → b * (f - y) * (1 - y) ≤ 4 * y) := by
  have hxf := he.trans hef
  have hd : 1 ≤ 1 - x + f := by linarith
  have hp : 0 < 1 - x + f := by linarith
  have hxy : x ≤ y := by
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [hr]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxf) (sub_nonneg.mpr hX.le)]
  have hfy : y ≤ f := by
    nlinarith only [hr, mul_le_mul_of_nonneg_left hd (hx.trans hxy)]
  have hy : 0 < 1 - y := by linarith
  have hstep (h : 0 < B - 4) : b * (y - x) ≤ 4 := by
    calc
      _ ≤ b * (y - x) * (1 - x + f) := le_mul_of_one_le_right
        (mul_nonneg hb.le (sub_nonneg.mpr hxy)) hd
      _ = b * (f - e) * (1 - x) + b * (e - x) * (1 - x) := by
        linear_combination b * hr
      _ ≤ 4 * (1 - x) + 4 * x :=
        add_le_add (mul_le_mul_of_nonneg_right (hinc h) (by linarith))
          (hbase (by linarith))
      _ = 4 := by ring
  refine ⟨hfy, (div_le_iff₀ hy).mpr ?_, ?_⟩
  · by_cases h : 0 < B - 4
    · nlinarith only [hC,hstep h,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hxy)]
    · by_cases h₀ : 0 ≤ C
      · exact (le_of_not_gt h).trans (mul_nonneg h₀ hy.le)
      nlinarith only [hC, mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h₀)
        (sub_nonneg.mpr hxy)]
  intro h
  calc
    _ = b * (y - x) * y := by linear_combination -b * hr
    _ ≤ 4 * y := mul_le_mul_of_nonneg_right (hstep h) (hx.trans hxy)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
