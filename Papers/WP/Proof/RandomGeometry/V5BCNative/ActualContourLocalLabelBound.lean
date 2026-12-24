import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourSmallAngleLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Original signed log - sine label moves are bounded by the same actual
cubic small - angle event already measured under the original finite law. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

private theorem sine_lower_at_original_angle {ε θ : ℝ} (hε : 0 < ε) (h₁ : ε ≤ θ)
    (h₂ : ε ≤ Real.pi - θ) : (2 / Real.pi) * ε ≤ Real.sin θ := by
  have hScale : 0 ≤ 2 / Real.pi := by positivity
  by_cases h : θ ≤ Real.pi / 2
  · exact (mul_le_mul_of_nonneg_left h₁ hScale).trans (Real.mul_le_sin (hε.le.trans h₁) h)
  · rw [← Real.sin_pi_sub θ]
    exact (mul_le_mul_of_nonneg_left h₂ hScale).trans
      (Real.mul_le_sin (hε.le.trans h₂) (by linarith))

private theorem original_log_sine_ratio_bound (ε a b : ℝ) (hε : 0 < ε)
    (ha₁ : ε ≤ a) (ha₂ : ε ≤ Real.pi - a) (hb₁ : ε ≤ b) (hb₂ : ε ≤ Real.pi - b) :
    |2 * Real.log (Real.sin a / Real.sin b)| ≤ 2 * Real.log (Real.pi / (2*ε)) := by
  let c := (2 / Real.pi) * ε
  have hc : 0 < c := by dsimp [c]; positivity
  have hsa := sine_lower_at_original_angle hε ha₁ ha₂
  have hsb := sine_lower_at_original_angle hε hb₁ hb₂
  have hPa : 0 < Real.sin a := hc.trans_le hsa
  have hPb : 0 < Real.sin b := hc.trans_le hsb
  have hLa := Real.log_le_log hc hsa
  have hLb := Real.log_le_log hc hsb
  have hZa := Real.log_nonpos hPa.le (Real.sin_le_one a)
  have hZb := Real.log_nonpos hPb.le (Real.sin_le_one b)
  have hRecip : Real.pi / (2 * ε) = c⁻¹ := by
    dsimp [c]
    field_simp
  rw [Real.log_div hPa.ne' hPb.ne',hRecip,Real.log_inv,abs_le]
  constructor <;> linarith

/-- At each original cubic vertex the two true signed log - sine label
increments have a uniform deterministic logarithmic bound. -/
theorem actual_cubic_label_increments_le_log (ε : ℝ) (hε : 0 < ε) (t : FiniteTree)
    (ht : t ∉ originalContourSmallAngleEvent ε) (j : CubicIndex t.1) :
    let a := (cubicAngles t.1 t.2 j).1
    let b := (cubicAngles t.1 t.2 j).2
    |leftLabelIncrement a b| ≤ 2 * Real.log (Real.pi / (2 * ε)) ∧
      |rightLabelIncrement a b| ≤ 2 * Real.log (Real.pi / (2 * ε)) := by
  intro a b
  obtain ⟨ha,hb,hc⟩ := actual_cubicAngles_gt_of_not_small ε t ht j
  change ε < a at ha
  change ε < b at hb
  change ε < Real.pi - (a + b) at hc
  exact ⟨original_log_sine_ratio_bound ε a (a + b) hε ha.le (by linarith)
      (by linarith) hc.le,
    original_log_sine_ratio_bound ε b (a + b) hε hb.le (by linarith)
      (by linarith) hc.le⟩

end WP.V5.Brownian.BC
