import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleFirst

/-! Removing the radial part without changing the circle character. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
open Physical.Surgery


def normalized (z : ℂ) := z / (‖z‖ : ℂ)

theorem normalize_unit {z : ℂ} (hz : z ≠ 0) : ‖normalized z‖ = 1 := by
  rw [normalized,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz)]

theorem normalize_turn (z : ℂ) (t : ℝ) :
    normalized (z * wave t) = normalized z * wave t := by
  rw [normalized,normalized,norm_mul,wave_norm,mul_one]
  ring

theorem normalize_regular {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ 1 normalized z := by
  have hm : ContDiffAt ℝ 1 (fun y : ℂ => (‖y‖ : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_id.norm ℝ hz)
  unfold normalized
  simp only [div_eq_mul_inv]
  exact contDiffAt_id.mul (hm.inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)))

theorem near_unit {z w : ℂ} (hz : ‖z‖ = 1) (hd : ‖w - z‖ ≤ 1 / 4) :
    w ≠ 0 ∧ ‖normalized w‖ = 1 ∧ ‖normalized w - z‖ ≤ 1 / 2 := by
  have hn : w ≠ 0 := by
    intro he
    rw [he,zero_sub,norm_neg,hz] at hd
    norm_num at hd
  refine ⟨hn,normalize_unit hn,?_⟩
  have he : normalized w - w = ↑(1 - ‖w‖) * normalized w := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul,normalized,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))]
  have hm : ‖normalized w - w‖ ≤ ‖w - z‖ := by
    rw [he,norm_mul,normalize_unit hn,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_sub_comm,← hz]
    exact abs_norm_sub_norm_le w z
  have h := dist_triangle (normalized w) w z
  simp only [dist_eq_norm] at h
  linarith

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
