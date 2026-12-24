import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossWExponent

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

def crossLow (g m : ℕ) := 1 - (m : ℝ) / (3 * g - 147 / 40 : ℝ)

def crossShape (T : ℝ → ℕ → ℝ) (g m : ℕ) := crossLow g m * T (crossTarget g) m

theorem cross_linear {m A B R : ℝ} (hm : m ≤ A) (hA : 0 < A) (hB : A ≤ B)
    (h : B - m ≤ R * (A - m)) : 1 - m / B ≤ R * (1 - m / A) := by
  have hb := hA.trans_le hB
  calc
    1 - m / B = (B - m) / B := by field_simp
    _ ≤ (B - m) / A := div_le_div_of_nonneg_left (by linarith) hA hB
    _ ≤ R * (A - m) / A := div_le_div_of_nonneg_right h hA.le
    _ = R * (1 - m / A) := by field_simp

theorem cross_B_scale {T : ℝ → ℕ → ℝ} (L : CrossModel T) {g m : ℕ}
    (hg : 30 ≤ g) (hm : m ≤ 3 * g - 5) :
    (1 - m / (3 * g - 1 : ℝ)) * T (crossTarget g) m ≤ 61 / 20 * crossShape T g m := by
  have hu : 30 ≤ (g : ℝ) := by exact_mod_cast hg
  have hv : (m : ℝ) + 5 ≤ 3 * g := by exact_mod_cast (show m + 5 ≤ 3 * g by omega)
  rw [crossShape, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (L.nonneg (by unfold crossTarget; linarith) _)
  unfold crossLow
  exact cross_linear (by linarith) (by linarith) (by linarith) (by linarith)

theorem cross_W_scale {T : ℝ → ℕ → ℝ} (L : CrossModel T) {g m : ℕ}
    (hg : 30 ≤ g) (hm : m ≤ 3 * g - 5) :
    (1 - m / (3 * g - 27 / 20 : ℝ)) * T (crossTarget g + 13 / 50) m ≤
      17 / 4 * crossShape T g m := by
  have hu : 30 ≤ (g : ℝ) := by exact_mod_cast hg
  have hv : (m : ℝ) + 5 ≤ 3 * g := by exact_mod_cast (show m + 5 ≤ 3 * g by omega)
  have hr : 1 - m / (3 * g - 27 / 20 : ℝ) ≤ 17 / 6 * crossLow g m :=
    by unfold crossLow; exact cross_linear (by linarith) (by linarith) (by linarith) (by linarith)
  have he := cross_growth L hg (by omega : m ≤ 3 * g - 2)
  have hp : 0 ≤ 1 - m / (3 * g - 27 / 20 : ℝ) :=
    sub_nonneg.mpr ((div_le_one (by linarith : 0 < 3 * (g : ℝ) - 27 / 20)).mpr (by linarith))
  refine (mul_le_mul hr he (L.nonneg (by unfold crossTarget; linarith) _) (hp.trans hr)).trans ?_
  unfold crossShape
  exact le_of_eq (by ring)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
