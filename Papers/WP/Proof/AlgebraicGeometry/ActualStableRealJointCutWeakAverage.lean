import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakRise

/-! Testing a signed density by a shrinking derivative and a vanishing factor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


variable {s r t x : ℝ} {p : ℝ → ℝ}

theorem average_left (hs : 0 < s) (hx : x ≤ s) (p : ℝ → ℝ) :
    averageOn s p x = 0 := by
  apply intervalIntegral.integral_zero_ae
  filter_upwards with y hy
  rw [uIoc_of_ge hx] at hy
  rw [rise_first hs hy.2, zero_mul]

theorem average_right (hs : 0 < s) (hx : 2 * s ≤ x) (hp : Continuous p) :
    averageOn s p x = averageOn s p (2 * s) := by
  have hc : Continuous (fun y => deriv (rise s) y * p y) := (contDiff_one_iff_deriv.mp
    (rise_smooth s)).2.mul hp
  have he : (∫ y in 2 * s..x, deriv (rise s) y * p y) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards with y hy
    rw [uIoc_of_le hx] at hy
    rw [rise_last hs hy.1.le, zero_mul]
  unfold averageOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable s (2 * s))
    (hc.intervalIntegrable (2 * s) x), he, add_zero]

theorem average_small (hp : Continuous p) (h₀ : p 0 = 0) :
    Tendsto (fun s => averageOn s p (2 * s)) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hp.continuousAt (x := 0)) (ε / 2)
    (by positivity)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < δ / 2 by positivity))] with s hs hδ'
  change 0 < s at hs
  change s < δ / 2 at hδ'
  rw [dist_zero_right, averageOn]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le
    (show s ≤ 2 * s by linarith) ?_
    (Continuous.intervalIntegrable
      (continuous_const (y := ε / 2) |>.mul (contDiff_one_iff_deriv.mp (rise_smooth s)).2)
      _ _)) ?_
  · filter_upwards with y hy
    have h : 0 < y := hs.trans hy.1
    have h₁ := hd (show dist y 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_pos h]
      linarith [hy.2])
    rw [h₀, dist_zero_right] at h₁
    rw [norm_mul, Real.norm_of_nonneg (rise_nonneg hs y), mul_comm]
    exact mul_le_mul_of_nonneg_right h₁.le (rise_nonneg hs y)
  simp only [Pi.mul_apply]
  rw [intervalIntegral.integral_const_mul, rise_mass hs, mul_one]
  linarith

theorem average_test (hp : Continuous p) (hs : 0 < s) (ht : s ≤ t) (hr : 2 * t < r) :
    let f := fun x => averageOn s p x - averageOn s p (2 * s) * rise t x
    ContDiff ℝ 1 f ∧ OnStrip r f ∧ ∀ x,
      deriv f x = deriv (rise s) x * p x - averageOn s p (2 * s) * deriv (rise t) x := by
  intro f
  obtain ⟨ha, hd⟩ := average_derivative hp s
  refine ⟨ha.sub (contDiff_const.mul (rise_smooth t)), ⟨s, 2 * t, hs, hr, ?_⟩, ?_⟩
  · intro z hz
    rcases le_or_gt z s with h | h
    · simp [f, average_left hs h, rise_left (hs.trans_le ht) (h.trans ht)]
    have hh := le_of_not_gt (fun hi => hz ⟨h, hi⟩)
    simp [f, average_right hs (show 2 * s ≤ z by linarith) hp,
      rise_right (hs.trans_le ht) hh]
  intro y
  have h := (ha.differentiable (by simp) y).hasDerivAt.sub
    (((rise_smooth t).differentiable (by simp) y).hasDerivAt.const_mul (averageOn s p (2 * s)))
  rw [hd] at h
  exact h.deriv

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
