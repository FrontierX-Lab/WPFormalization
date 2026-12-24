import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistHarnack

/-! A separation witness controls the logarithmic derivative of a punctured-disc coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Metric Set Filter
open scoped Topology ContDiff ComplexConjugate Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

variable {z w : ℂ} {r : ℝ} {f g : ℂ → ℂ}

theorem waist_log_bound (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball z (2 * r)))
    (hn : ∀ y ∈ ball z (2 * r), f y ≠ 0) (hb : ∀ y ∈ ball z (2 * r), ‖f y‖ < 1)
    (hw : w ∈ ball z (r / 2)) :
    ‖deriv f w / f w‖ ≤ 12 * (-Real.log ‖f z‖) / r := by
  obtain ⟨L,hL,he⟩ := waist_log_branch (by positivity) hf hn
  let G := fun y => -Complex.I * L y
  have hg : DifferentiableOn ℂ G (ball z (2 * r)) := hL.const_mul _
  have hi (y : ℂ) (hy : y ∈ ball z (2 * r)) : (G y).im = -Real.log ‖f y‖ := by
    simp [G,Complex.mul_im,(he y hy).2.2]
  have hp (y : ℂ) (hy : y ∈ ball z (2 * r)) : 0 < (G y).im := by
    rw [hi _ hy]
    exact neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr (hn y hy)) (hb y hy))
  have hs : ball w r ⊆ ball z (2 * r) := by
    intro y hy
    rw [mem_ball] at hy hw ⊢
    linarith [dist_triangle y w z]
  have hy := hs (mem_ball_self hr)
  have hd := Physical.Boundary.developing_derivative hr (hg.mono hs) (fun y h => hp y (hs h))
  have hx := waist_harnack hr hg hp hw
  have hG : deriv G w = -Complex.I * deriv L w :=
    ((hL.differentiableAt (isOpen_ball.mem_nhds hy)).hasDerivAt.const_mul _).deriv
  rw [hG,(he w hy).2.1,norm_mul,norm_neg,Complex.norm_I,one_mul] at hd
  rw [hi z (mem_ball_self (by positivity))] at hx
  exact hd.trans (div_le_div_of_nonneg_right (by linarith) hr.le)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
