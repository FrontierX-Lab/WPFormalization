import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistErrorSlice

/-! A translated period of a holomorphic logarithm in the smaller strip disc. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Metric
open scoped Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Path

local notation "τ" => (2 * (π : ℂ) * Complex.I)

theorem waist_error_line {L D E : ℝ} {k : ℤ} {w : ℂ} {G : ℂ → ℂ}
    (hw : ‖w‖ + L < D)
    (hg : DifferentiableOn ℂ G (ball 0 D))
    (hb : ∀ z ∈ ball (0 : ℂ) D, L * ‖deriv G z - k * τ / L‖ ≤ E) :
    (∀ s ∈ Icc (0 : ℝ) L, w + s ∈ ball (0 : ℂ) D) ∧
    ContinuousOn (fun s : ℝ => deriv G (w + s)) (Icc 0 L) ∧
      ∀ s ∈ Icc (0 : ℝ) L, L * ‖deriv G (w + s) - k * τ / L‖ ≤ E := by
  have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) L) : w + s ∈ ball (0 : ℂ) D := by
    rw [mem_ball_zero_iff]
    apply (norm_add_le _ _).trans_lt
    rw [Complex.norm_real,Real.norm_of_nonneg hs.1]
    exact (add_le_add_right hs.2 _).trans_lt hw
  refine ⟨hmem,?_,fun s hs => hb _ (hmem s hs)⟩
  intro s hs
  have ha := hg.analyticAt (isOpen_ball.mem_nhds (hmem s hs))
  exact (ha.deriv.continuousAt.comp (f := fun t : ℝ => w + t)
    (continuous_const.add Complex.continuous_ofReal).continuousAt).continuousWithinAt

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Path
