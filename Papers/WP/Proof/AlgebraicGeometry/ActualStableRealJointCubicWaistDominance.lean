import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistRise

/-! The inner part of a short logarithmic strip surrounds both marked centres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Metric Set Filter
open scoped Topology ContDiff ComplexConjugate Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

variable {z w : ℂ} {r : ℝ} {f g : ℂ → ℂ}

local notation "τ" => (2 * (π : ℂ) * Complex.I)
variable {L D : ℝ} {k : ℤ}

theorem waist_dominance (hr : 0 < r) (hL : 0 < L) (hs : L < r / 4)
    (hk : k = 1 ∨ k = -1)
    (hf : DifferentiableOn ℂ f (ball 0 r))
    (hb : ∀ y ∈ ball (0 : ℂ) r, L * ‖deriv f y - k * τ / L‖ ≤ 1)
    (hw : ∀ w ∈ ball (0 : ℂ) r, ∃ s ∈ Icc (0 : ℝ) L,
      D / 2 < ‖Complex.exp (f (w + s))‖)
    (hz : z ∈ ball (0 : ℂ) (r / 8)) :
    D < ‖Complex.exp (f z)‖ ∧
      D / 2 * Real.exp (r / L) < ‖Complex.exp (f z)‖ := by
  let w := ((k * (r / 2) : ℝ) : ℂ) * Complex.I
  have hu : ‖w‖ = r / 2 := by
    rw [show w = ((k * (r / 2) : ℝ) : ℂ) * Complex.I from rfl,
      norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_mul,abs_of_pos (half_pos hr)]
    rcases hk with rfl|rfl <;> simp
  obtain ⟨s,hsk,he⟩ := hw w (mem_ball_zero_iff.mpr (hu.trans_lt (half_lt_self hr)))
  have hv : w + (s : ℂ) ∈ ball (0 : ℂ) (3 * r / 4) := by
    rw [mem_ball_zero_iff]
    apply (norm_add_le _ _).trans_lt
    rw [hu,Complex.norm_real,Real.norm_of_nonneg hsk.1]
    linarith [hsk.2]
  have ha := waist_log_rise hr hL hk hf hb hz hv (by simp [w,Complex.mul_im])
  have hp := (div_le_iff₀' hL).mpr ha
  have hi : Real.exp (r / L) * ‖Complex.exp (f (w + s))‖ ≤ ‖Complex.exp (f z)‖ := by
    rw [Complex.norm_exp,Complex.norm_exp,← Real.exp_add,Real.exp_le_exp]
    linarith
  refine ⟨?_,(mul_lt_mul_of_pos_right he (Real.exp_pos _)).trans_le
    ((mul_comm _ _).trans_le hi)⟩
  have ht : 2 ≤ Real.exp (r / L) := by
    have h : 1 < r / L := (lt_div_iff₀ hL).mpr (by linarith)
    linarith [Real.add_one_le_exp (r / L)]
  exact lt_of_lt_of_le (by linarith : D < 2 * ‖Complex.exp (f (w + s))‖)
    ((mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans hi)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
