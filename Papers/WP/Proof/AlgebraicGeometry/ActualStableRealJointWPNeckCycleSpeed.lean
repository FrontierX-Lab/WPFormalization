import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCyclePathPlot

/-! The logarithmic angular derivative of the projected unit is one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
open Physical.Surgery


local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)

theorem wave_deriv (t : ℝ) : HasDerivAt wave (wave t * Ω) t := by
  unfold wave
  simpa [mul_comm] using ((hasDerivAt_id' t).ofReal_comp.mul_const Ω).cexp

theorem wave_speed {Y : Type} {b : ℝ → Y} {w : Y → ℂ} {z : ℂ} (hz : ‖z‖ = 1)
    (h : ∀ a, w (b a) = z * wave a) (t : ℝ) :
    HasDerivAt (w ∘ b) (w (b t) * Ω) t ∧
    (deriv (w ∘ b) t / w (b t)).im / (2 * Real.pi) = 1 := by
  have hd : HasDerivAt (w ∘ b) (w (b t) * Ω) t := by
    rw [show w ∘ b = fun a => z * wave a from funext h,h t,mul_assoc]
    exact (wave_deriv t).const_mul z
  have hn : w (b t) ≠ 0 := by
    rw [h]
    exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [hz]; norm_num)) (wave_ne t)
  refine ⟨hd,?_⟩
  rw [hd.deriv,mul_div_cancel_left₀ _ hn]
  simp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
