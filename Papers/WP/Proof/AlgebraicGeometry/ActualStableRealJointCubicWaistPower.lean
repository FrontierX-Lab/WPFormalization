import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistGain

/-! Iterate the cancellation on concentric discs of the physical logarithmic strip. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Metric Set Filter
open scoped Topology ContDiff ComplexConjugate Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

variable {z w : ℂ} {r : ℝ} {f g : ℂ → ℂ}

variable {L B : ℝ}

theorem period_power (n : ℕ) (hr : 0 < r) (hL : 0 < L) (hs : L < r)
    (hf : DifferentiableOn ℂ f (ball z ((2 * (n : ℝ) + 1) * r)))
    (hb : ∀ y ∈ ball z ((2 * (n : ℝ) + 1) * r), ‖f y‖ ≤ B)
    (hp : ∀ y ∈ ball z ((2 * (n : ℝ) + 1) * r),
      (∫ t in (0 : ℝ)..L, f (y + t)) = 0) :
    ‖f z‖ ≤ B * (L / r) ^ n := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero,mul_one]
    exact hb z (mem_ball_self (by positivity))
  | succ n ih =>
    have hs' : 2 * r ≤ (2 * ((n + 1 : ℕ) : ℝ) + 1) * r := by
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hr.le]
    rw [pow_succ,← mul_assoc]
    apply period_gain hr hL hs (hf.mono (ball_subset_ball hs')) _
      (hp z (mem_ball_self (by positivity)))
    intro y hy
    have he : ball y ((2 * (n : ℝ) + 1) * r) ⊆
        ball z ((2 * ((n + 1 : ℕ) : ℝ) + 1) * r) := by
      intro u hu
      rw [mem_ball] at hu hy ⊢
      push_cast
      linarith [dist_triangle u y z]
    exact ih (hf.mono he) (fun u h => hb u (he h)) (fun u h => hp u (he h))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
