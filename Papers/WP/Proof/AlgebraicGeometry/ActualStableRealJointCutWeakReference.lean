import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakAverage

/-! The signed pushforward on the open interval is a constant times Lebesgue measure. -/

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


variable {N : ℕ} {μ F : Fin N → RealModel d → ℝ} {r s t : ℝ} {p : ℝ → ℝ}

theorem NullDerivative.reference (h : NullDerivative r μ F) (hm : ∀ k, Measurable (μ k))
    (ht : 0 < t) (hr : 4 * t < r) (k : Fin N) :
    Integrable (fun y => deriv (rise t) (μ k y) * F k y) := by
  let f := rise t - rise (2 * t)
  have hs : OnStrip r f := by
    refine ⟨t, 4 * t, ht, hr, fun x hx => ?_⟩
    rcases le_or_gt x t with h₁ | h₁
    · simp [f, rise_left ht h₁, rise_left (show 0 < 2 * t by positivity)
        (show x ≤ 2 * t by linarith)]
    have h₂ : 4 * t ≤ x := le_of_not_gt fun hh => hx ⟨h₁, hh⟩
    simp [f, rise_right ht (show 2 * t ≤ x by linarith),
      rise_right (show 0 < 2 * t by positivity) (show 2 * (2 * t) ≤ x by linarith)]
  have hi := (h f ((rise_smooth t).sub (rise_smooth (2 * t))) hs).1 k
  refine (hi.indicator (measurableSet_le (hm k) (measurable_const (a := 2 * t)))).congr ?_
  filter_upwards with y
  by_cases hy : μ k y ≤ 2 * t
  · rw [indicator_of_mem (show y ∈ {a | μ k a ≤ 2 * t} from hy), show deriv f (μ k y) = _ from
      (((rise_smooth t).differentiable (by simp) (μ k y)).hasDerivAt.sub
        (((rise_smooth (2 * t)).differentiable (by simp) (μ k y)).hasDerivAt)).deriv,
      rise_first (show 0 < 2 * t by positivity) hy, sub_zero]
  rw [indicator_of_notMem (show y ∉ {a | μ k a ≤ 2 * t} from hy), rise_last ht (le_of_not_ge hy),
    zero_mul]

theorem NullDerivative.average (h : NullDerivative r μ F) (hm : ∀ k, Measurable (μ k))
    (hp : Continuous p) (hs : 0 < s) (ht : s ≤ t) (hr : 4 * t < r) :
    (∀ k, Integrable (fun y => deriv (rise s) (μ k y) * p (μ k y) * F k y)) ∧
    (∑ k, ∫ y, deriv (rise s) (μ k y) * p (μ k y) * F k y) =
      averageOn s p (2 * s) * ∑ k, ∫ y, deriv (rise t) (μ k y) * F k y := by
  obtain ⟨hf, hB, he⟩ := average_test hp hs ht (show 2 * t < r by linarith)
  obtain ⟨hi, hz⟩ := h _ hf hB
  have hq := h.reference hm (hs.trans_le ht) hr
  let c := averageOn s p (2 * s)
  have h₁ (k) := (hq k).const_mul c
  have h₂ (k) : Integrable (fun y => deriv (rise s) (μ k y) * p (μ k y) * F k y) := by
    refine ((hi k).add (h₁ k)).congr ?_
    filter_upwards with y
    rw [Pi.add_apply, he, sub_mul, mul_assoc c, sub_add_cancel]
  refine ⟨h₂, ?_⟩
  rw [← sub_eq_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Eq.trans ?_ hz
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul, ← integral_sub (h₂ k) (h₁ k)]
  apply integral_congr_ae
  filter_upwards with y
  rw [he, sub_mul, mul_assoc c]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
