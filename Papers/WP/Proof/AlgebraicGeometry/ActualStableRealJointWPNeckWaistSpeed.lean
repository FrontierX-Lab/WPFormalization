import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCircleSpeed

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open ComplexEtale Physical Physical.Weak WP.Geometry.Cohomology
variable {d : ℕ}
local notation "V" => RealModel d
variable {z : RealModel d → ℂ} {B : RealModel d → ℝ} {x : RealModel d}
local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)

theorem phase_stationary (hz : ContDiffAt ℝ 1 z x) (hn : z x ≠ 0)
    (hm : ContDiffAt ℝ 1 B x)
    {c : ℝ → V} {τ : V} (h₀ : c 0 = x) (hd : HasDerivAt c τ 0)
    (ht : ∀ᶠ t in 𝓝 (0 : ℝ), unitPhase (z (c t)) (B (c t)) = unitPhase (z x) (B x)) :
    corrected z B x ![τ] = 0 := by
  have h := (read_phase_derivative hz hn
    (by rw [inv_mul_cancel₀ hn]; exact Complex.one_mem_slitPlane) hm).1
  let r := fun y => readPhase (z x) (z y) (B y)
  have hr : HasFDerivAt r (fderiv ℝ r x) (c 0) := by
    rw [h₀]
    exact (h.differentiableAt one_ne_zero).hasFDerivAt
  apply (hr.comp_hasDerivAt 0 hd).unique
  apply (hasDerivAt_const (0 : ℝ) (r x)).congr_of_eventuallyEq
  have hc : Tendsto c (𝓝 0) (𝓝 x) := h₀ ▸ hd.continuousAt.tendsto
  have ht' : ContinuousAt (r ∘ c) 0 := hr.continuousAt.comp hd.continuousAt
  apply (small_character (ht'.sub (continuousAt_const (y := r x))) (by simp [h₀]) ?_).mono
  · exact fun _ hy => sub_eq_zero.mp hy
  filter_upwards [ht, hc.eventually (hz.continuousAt.eventually_ne hn)] with t he hn'
  rw [read_character hn hn', read_character hn hn] at he
  change Complex.exp (((r (c t) - r x : ℝ) : ℂ) * Ω) = 1
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, div_eq_iff (Complex.exp_ne_zero _), one_mul]
  exact he

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
