import Papers.WP.Proof.Geometry.ActualPhysicalHalfCollarArea.ActualSmallCircumferenceCollarWidth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The paper's conductance asymptotic is proved for the SAME full physical
resistance. The error is proportional to delta/b, not a supplied estimate. -/

noncomputable section

namespace WP.V5.Stage1.FermiCollar

theorem trimming_sqrt_ge_half (ell b : ℝ) (hell : 0 < ell) (hb : ell ≤ b / 2) :
    b / 2 ≤ Real.sqrt (b ^ 2 - ell ^ 2) := by
  have hbpos : 0 < b := by linarith
  have hsq : 0 ≤ b ^ 2 - ell ^ 2 := by nlinarith
  have he := Real.sq_sqrt hsq
  have hp := Real.sqrt_nonneg (b ^ 2 - ell ^ 2)
  nlinarith

theorem fullResistance_at_trimming_complement (ell b : ℝ) (hell : 0 < ell) (hb : ell < b) :
    fullResistance (physicalTrimmingRadius ell b) =
      Real.pi - 2 * Real.arctan (ell / Real.sqrt (b ^ 2 - ell ^ 2)) := by
  have hs : 0 < Real.sqrt (b ^ 2 - ell ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have ha := Real.arctan_inv_of_pos (div_pos hs hell)
  rw [inv_div] at ha
  rw [fullResistance_at_physical_trimming ell b hell hb.le]
  linarith

theorem actual_trimming_resistance_error (ell b : ℝ) (hell : 0 < ell) (hb : ell ≤ b / 2) :
    0 ≤ Real.pi - fullResistance (physicalTrimmingRadius ell b) ∧
    Real.pi - fullResistance (physicalTrimmingRadius ell b) ≤ 4 * ell / b := by
  have hbpos : 0 < b := by linarith
  have helt : ell < b := by linarith
  have hs := trimming_sqrt_ge_half ell b hell hb
  have hspos : 0 < Real.sqrt (b ^ 2 - ell ^ 2) := lt_of_lt_of_le (by linarith) hs
  have har := Real.arctan_nonneg.mpr (div_nonneg hell.le hspos.le)
  have hle := Real.arctan_le_self (div_nonneg hell.le hspos.le)
  have hdiv : ell / Real.sqrt (b ^ 2 - ell ^ 2) ≤ 2 * ell / b := by
    apply (div_le_div_iff₀ hspos hbpos).mpr
    nlinarith
  rw [fullResistance_at_trimming_complement ell b hell helt]
  constructor
  · linarith
  · calc
      Real.pi - (Real.pi - 2 * Real.arctan (ell / Real.sqrt (b ^ 2 - ell ^ 2))) =
          2 * Real.arctan (ell / Real.sqrt (b ^ 2 - ell ^ 2)) := by ring
      _ ≤ 2 * (2 * ell / b) := mul_le_mul_of_nonneg_left (hle.trans hdiv) (by norm_num)
      _ = 4 * ell / b := by ring

theorem actual_trimming_conductance_error (ell delta b : ℝ) (hell : 0 < ell)
    (hdelta : ell ≤ delta) (hsmall : delta ≤ b / 4) :
    ell / Real.pi ≤ conductance ell (physicalTrimmingRadius ell b) ∧
    conductance ell (physicalTrimmingRadius ell b) ≤
      (ell / Real.pi) * (1 + 4 * delta / b) := by
  have hbpos : 0 < b := by linarith
  have hdpos : 0 < delta := lt_of_lt_of_le hell hdelta
  have hhalf : ell ≤ b / 2 := by linarith
  obtain ⟨herror0, herror⟩ := actual_trimming_resistance_error ell b hell hhalf
  have hIpos := fullResistance_pos (physicalTrimmingRadius ell b)
    (physicalTrimmingRadius_pos ell b hell (by linarith))
  have hratio : 4 * ell / b ≤ 1 := (div_le_iff₀ hbpos).mpr (by linarith)
  have hIone : 1 ≤ fullResistance (physicalTrimmingRadius ell b) := by
    linarith [Real.pi_gt_three]
  have hdeltaRatio : 0 ≤ 4 * delta / b := by positivity
  have herror' : Real.pi - fullResistance (physicalTrimmingRadius ell b) ≤ 4 * delta / b :=
    herror.trans (div_le_div_of_nonneg_right (by linarith) hbpos.le)
  unfold conductance
  constructor
  · exact div_le_div_of_nonneg_left hell.le hIpos (by linarith)
  · apply (div_le_iff₀ hIpos).mpr
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply (le_div_iff₀ Real.pi_pos).mpr
    have hmul := mul_le_mul_of_nonneg_left hIone hdeltaRatio
    have hmain : Real.pi ≤ fullResistance (physicalTrimmingRadius ell b) *
        (1 + 4 * delta / b) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hmain hell.le]

end WP.V5.Stage1.FermiCollar
