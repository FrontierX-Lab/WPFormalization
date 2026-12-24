import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropBounds
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropSeriesDelta

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

local notation "cf" => PowerSeries.coeff
local notation "K₀" => Bessel.K 0
local notation "K₁" => Bessel.K 1
local notation "K₂" => Bessel.K 2
local notation "C₀" => Real.pi ^ 2 / 30

theorem delta_bounds (P : PsiTheory) {g k m : ℕ} {a b : ℝ} (hg : 2 ≤ g)
    (he : k + m + 1 = 3 * g - 2) (h : Box P g k a b) :
    2 / 3 * a * row P g m ≤ cf m (Bessel.deltaSeries g (PowerSeries.mk (row P g))) ∧
      cf m (Bessel.deltaSeries g (PowerSeries.mk (row P g))) ≤ 2 / 3 * b * row P g m := by
  obtain ⟨hl,hu⟩ := residual_bounds P hg he h
  have hp := Real.pi_pos
  have hpos : 0 ≤ 10 / Real.pi ^ 2 := by positivity
  have hmul (c : ℝ) : 10 / Real.pi ^ 2 * (c * (Real.pi ^ 2 / 15) * row P g m) =
      2 / 3 * c * row P g m := by field_simp; ring
  rw [delta_eq P hg (by omega),← hmul,← hmul]
  exact ⟨mul_le_mul_of_nonneg_left hl hpos,mul_le_mul_of_nonneg_left hu hpos⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
