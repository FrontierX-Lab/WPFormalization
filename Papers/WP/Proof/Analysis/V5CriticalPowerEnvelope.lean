import Mathlib

noncomputable section
namespace WP.Analysis.V5

lemma critical_power_envelope (h : ℕ) (hh : 16 ≤ h) (t : ℝ) :
    Real.rpow (1+t^2/(4*(h:ℝ))) (-(h:ℝ)/8) ≤
      Real.rpow (1+t^2/64) (-2:ℝ) := by
  have hhR : (16:ℝ) ≤ h := by exact_mod_cast hh
  have hp : (0:ℝ) < h := by linarith
  have hs : (-1:ℝ) ≤ t^2/(4*(h:ℝ)) := by
    have : 0 ≤ t^2/(4*(h:ℝ)) := by positivity
    linarith
  have hr : (1:ℝ) ≤ (h:ℝ)/16 := by linarith
  have he := one_add_mul_self_le_rpow_one_add hs hr
  have hleft : 1+(h:ℝ)/16*(t^2/(4*(h:ℝ))) = 1+t^2/64 := by field_simp; ring
  rw [hleft] at he
  have hb := Real.rpow_le_rpow_of_nonpos (by positivity : (0:ℝ) < 1+t^2/64) he (by norm_num : (-2:ℝ) ≤ 0)
  rw [←Real.rpow_mul (by positivity : (0:ℝ) ≤ 1+t^2/(4*(h:ℝ)))] at hb
  simpa only [show ((h:ℝ)/16)*(-2:ℝ) = -(h:ℝ)/8 by ring,Real.rpow_eq_pow] using hb

lemma critical_rescaled_arc_power (ε t : ℝ) (h : ℕ) (hε : 0 < ε) (hh : 0 < h) :
    (Real.rpow (1+(ε*t/Real.sqrt (h:ℝ))^2/(4*ε^2)) (-1/8:ℝ))^h =
      Real.rpow (1+t^2/(4*(h:ℝ))) (-(h:ℝ)/8) := by
  have hhR : (0:ℝ) < h := by exact_mod_cast hh
  have hb : 0 ≤ 1+(ε*t/Real.sqrt (h:ℝ))^2/(4*ε^2) := by positivity
  simp only [Real.rpow_eq_pow]
  rw [←Real.rpow_natCast,←Real.rpow_mul hb]
  congr 1
  · rw [div_pow,mul_pow,Real.sq_sqrt hhR.le]
    field_simp
  · ring

end WP.Analysis.V5
