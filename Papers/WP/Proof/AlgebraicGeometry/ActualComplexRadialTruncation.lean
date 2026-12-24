import Papers.WP.Proof.AlgebraicGeometry.ActualComplexRadialMean

/-! A smooth replacement of the logarithm at a simple zero. Its normalized
radial Laplacian integrates every harmonic germ to its value at the zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace Radial

variable {R : ℝ} (hR : 0 < R)

/-- Truncated logarithm of the squared radius. -/
def trunc (R t : ℝ) : ℝ :=
  Real.smoothTransition ((4 * t - R ^ 2) / R ^ 2) * Real.log t

include hR

theorem trunc_smooth : ContDiff ℝ ∞ (trunc R) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds (show 0 < R ^ 2 / 4 by positivity)] with u hu
    rw [trunc, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg R)), zero_mul]
  · apply ContDiffAt.mul _ (contDiffAt_id.log ht)
    exact Real.smoothTransition.contDiffAt.comp t
      (((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).div_const _)

theorem trunc_log {t : ℝ} (ht : R ^ 2 / 2 < t) : trunc R t = Real.log t := by
  rw [trunc, Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity)).mpr
    (by linarith)), one_mul]

def flux (R t : ℝ) : ℝ := t * deriv (trunc R) t

theorem flux_smooth : ContDiff ℝ ∞ (flux R) :=
  contDiff_id.mul ((trunc_smooth hR).of_le (by simp)).deriv'

theorem flux_one {t : ℝ} (ht : R ^ 2 / 2 < t) : flux R t = 1 := by
  have he : trunc R =ᶠ[𝓝 t] Real.log := by
    filter_upwards [lt_mem_nhds ht] with u hu using trunc_log hR hu
  rw [flux, he.deriv_eq, Real.deriv_log, mul_inv_cancel₀ (by linarith [sq_pos_of_pos hR])]

def cutoff : Profile R where
  positive := hR
  level := flux R
  density := deriv (flux R)
  continuous := (ContDiff.deriv' (n := ∞) ((flux_smooth hR).of_le (by simp))).continuous
  diff t := ((flux_smooth hR).differentiable (by simp) t).hasDerivAt
  start := by simp [flux]
  finish := flux_one hR (by linarith [sq_pos_of_pos hR])
  outside t ht := by
    have he : flux R =ᶠ[𝓝 t] (fun _ => 1) := by
      filter_upwards [lt_mem_nhds ht] with u hu
      exact flux_one hR (by linarith [sq_pos_of_pos hR])
    rw [he.deriv_eq, deriv_const']

theorem read_unit {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (hn : ∀ z ∈ closedBall 0 R, g z ≠ 0) :
    (∫ z, kernel (cutoff hR) z * Real.log (Complex.normSq (g z))) =
      Real.log (Complex.normSq (g 0)) := by
  apply mean
  have he : (fun z => Real.log (Complex.normSq (g z))) =
      (fun z => Real.log ‖g z‖) + (fun z => Real.log ‖g z‖) := by
    funext z
    simp [Complex.normSq_eq_norm_sq, Real.log_pow, two_mul]
  rw [he]
  intro z hz
  have h := (hg z hz).harmonicAt_log_norm (hn z hz)
  exact h.add h

end Radial

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
