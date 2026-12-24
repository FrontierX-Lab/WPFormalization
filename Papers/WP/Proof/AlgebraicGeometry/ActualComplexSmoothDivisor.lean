import Papers.WP.Proof.AlgebraicGeometry.ActualComplexRadialPotential

/-! Smooth representative of a simple zero, evaluated against the logarithm of any
nonzero holomorphic unit on the disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace Radial

variable {R : ℝ} (hR : 0 < R)

def localForm (R : ℝ) := dc J (fun z : ℂ => trunc R (‖z‖ ^ 2))

def zeroForm (R : ℝ) (z : ℂ) := -extDeriv (localForm R) z

include hR

theorem zeroForm_coeff (z : ℂ) : zeroForm R z ![1, Complex.I] = kernel (cutoff hR) z := by
  rw [zeroForm, ContinuousAlternatingMap.neg_apply, localForm, laplacian (trunc_smooth hR),
    neg_div, neg_neg]
  rfl

theorem zeroForm_outside {z : ℂ} (hz : R < ‖z‖) :
    zeroForm R z ![1, Complex.I] = 0 := by
  rw [zeroForm_coeff hR, outside _ hz]

theorem zeroForm_log {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (hn : ∀ z ∈ closedBall 0 R, g z ≠ 0) :
    (∫ z, zeroForm R z ![1, Complex.I] * Real.log (Complex.normSq (g z))) =
      Real.log (Complex.normSq (g 0)) := by
  simp only [zeroForm_coeff hR]
  exact read_unit hR hg hn

/-- The potential need only agree with the logarithm on the chosen disk. -/
theorem zeroForm_test {g : ℂ → ℂ} {f : ℂ → ℝ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (hn : ∀ z ∈ closedBall 0 R, g z ≠ 0)
    (he : ∀ z ∈ closedBall 0 R, f z = Real.log (Complex.normSq (g z))) :
    (∫ z, zeroForm R z ![1, Complex.I] * f z) = Real.log (Complex.normSq (g 0)) := by
  rw [← zeroForm_log hR hg hn]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ closedBall 0 R
  · rw [he z hz]
  · rw [mem_closedBall, dist_zero_right, not_le] at hz
    simp only [zeroForm_outside hR hz, zero_mul]

end Radial

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
