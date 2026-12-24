import Papers.WP.Proof.Geometry.ParabolicClosedHeight
import Mathlib.Analysis.SpecialFunctions.Arsinh

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CoreCuspBand
open WP.Geometry.HyperbolicCusps

/-- The displacement cut can be chosen arbitrarily deep while its actual
signed-period/height circumference becomes less than one. No universal
choice of height or width is claimed. -/
theorem exists_deep_band_parameters (q Y : ℝ) (hq : q ≠ 0) (hY : 0 < Y) :
    ∃ e E : ℝ, 0 < e ∧ e < E ∧ E < 1/4 ∧
      2 * Real.sinh E < 1 ∧ Y < Real.exp (cuspCutHeight q E) := by
  let a : ℝ := min (1/4) (|q|/(4*Y))
  have hqpos : 0 < |q| := abs_pos.mpr hq
  have ha : 0 < a := lt_min (by norm_num) (div_pos hqpos (by positivity))
  let E : ℝ := min (1/8) (Real.arsinh a)
  have hE : 0 < E := lt_min (by norm_num) (Real.arsinh_pos_iff.mpr ha)
  have hEq : E < 1/4 := (min_le_left _ _).trans_lt (by norm_num)
  have hs : Real.sinh E ≤ a := by
    calc
      _ ≤ Real.sinh (Real.arsinh a) := Real.sinh_le_sinh.mpr (min_le_right _ _)
      _ = a := Real.sinh_arsinh a
  have hspos : 0 < 2*Real.sinh E := mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hE)
  have hsmall : 2*Real.sinh E < 1 := by
    have ha4 : a ≤ 1/4 := min_le_left _ _
    linarith
  have hmul : Real.sinh E * (4*Y) ≤ |q| := by
    apply (le_div_iff₀ (by positivity : 0 < 4*Y)).mp
    exact hs.trans (min_le_right _ _)
  have hquot : Y < |q|/(2*Real.sinh E) := by
    apply (lt_div_iff₀ hspos).mpr
    nlinarith
  refine ⟨E/2,E,by positivity,by linarith,hEq,hsmall,?_⟩
  rw [cuspCutHeight,Real.exp_log (div_pos hqpos hspos)]
  exact hquot

end WP.V5.Stage1.CoreCuspBand
