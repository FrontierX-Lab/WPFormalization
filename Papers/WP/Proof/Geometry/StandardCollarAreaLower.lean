import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

namespace WP.Geometry.HyperbolicCollar

/-- The exact standard collar formula has a uniform positive lower bound
at every fixed positive length cutoff. This is purely real analysis. -/
theorem standard_collar_area_lower (ε L : ℝ) (hε : 0 < ε)
    (hL : 0 < L) (hsmall : L ≤ 2 * ε) :
    4 / Real.cosh ε ≤ 2 * L / Real.sinh (L / 2) := by
  have hx : 0 < L / 2 := half_pos hL
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hx
    Real.continuous_sinh.continuousOn (fun x _ => Real.hasDerivAt_sinh x)
  have hcε : c ≤ ε := by linarith [hc.2]
  have hcosh : Real.cosh c ≤ Real.cosh ε :=
    Real.cosh_le_cosh.mpr (by rw [abs_of_pos hc.1, abs_of_pos hε]; exact hcε)
  simp only [Real.sinh_zero, sub_zero] at he
  have hbound : Real.sinh (L / 2) ≤ (L / 2) * Real.cosh ε := by
    have hh : Real.sinh (L / 2) / (L / 2) ≤ Real.cosh ε := by rw [← he]; exact hcosh
    simpa only [mul_comm] using (div_le_iff₀ hx).mp hh
  apply (div_le_div_iff₀ (Real.cosh_pos _) (Real.sinh_pos_iff.mpr hx)).mpr
  nlinarith

theorem standard_collar_area_lower_pos (ε : ℝ) : 0 < 4 / Real.cosh ε :=
  div_pos (by norm_num) (Real.cosh_pos ε)

end WP.Geometry.HyperbolicCollar
