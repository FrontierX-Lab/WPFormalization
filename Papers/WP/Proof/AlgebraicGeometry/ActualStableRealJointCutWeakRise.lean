import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakPush

/-! Increasing test functions cutting off a shrinking interval of positive moments. -/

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


def rise (s x : ℝ) : ℝ := Real.smoothTransition (x / s - 1)

theorem rise_smooth (s : ℝ) : ContDiff ℝ 1 (rise s) :=
  (Real.smoothTransition.contDiff (n := 1)).comp ((contDiff_id.div_const s).sub contDiff_const)

variable {s x : ℝ}

theorem rise_left (hs : 0 < s) (hx : x ≤ s) : rise s x = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hs).mpr hx))

theorem rise_right (hs : 0 < s) (hx : 2 * s ≤ x) : rise s x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith [(le_div_iff₀ hs).mpr hx])

theorem rise_nonneg (hs : 0 < s) (x : ℝ) : 0 ≤ deriv (rise s) x := by
  apply Monotone.deriv_nonneg
  exact fun _ _ h => Real.smoothTransition.monotone
    (sub_le_sub_right (div_le_div_of_nonneg_right h hs.le) _)

theorem rise_first (hs : 0 < s) (hx : x ≤ s) : deriv (rise s) x = 0 := by
  apply IsLocalMin.deriv_eq_zero
  filter_upwards with y
  exact (rise_left hs hx).le.trans (Real.smoothTransition.nonneg _)

theorem rise_last (hs : 0 < s) (hx : 2 * s ≤ x) : deriv (rise s) x = 0 := by
  apply IsLocalMax.deriv_eq_zero
  filter_upwards with y
  exact (Real.smoothTransition.le_one _).trans (rise_right hs hx).ge

theorem rise_mass (hs : 0 < s) : (∫ x in s..(2 * s), deriv (rise s) x) = 1 := by
  obtain ⟨hd, hc⟩ := contDiff_one_iff_deriv.mp (rise_smooth s)
  rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x) (hc.intervalIntegrable _ _),
    rise_left hs le_rfl, rise_right hs le_rfl, sub_zero]

def averageOn (s : ℝ) (p : ℝ → ℝ) (z : ℝ) :=
  ∫ x in s..z, deriv (rise s) x * p x

theorem average_derivative {p : ℝ → ℝ} (hp : Continuous p) (s : ℝ) :
    ContDiff ℝ 1 (averageOn s p) ∧
      deriv (averageOn s p) = fun x => deriv (rise s) x * p x := by
  have hc := ((contDiff_one_iff_deriv.mp (rise_smooth s)).2.mul hp)
  have h (z : ℝ) : HasDerivAt (averageOn s p) (deriv (rise s) z * p z) z :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he := funext fun z => (h z).deriv
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun z => (h z).differentiableAt, ?_⟩, he⟩
  rw [he]
  exact hc

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
