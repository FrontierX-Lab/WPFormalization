import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogScale

/-! Compare the shrinking annuli with the logarithmic height at the collision divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge



theorem nonsummable : ¬ Summable step := by
  rw [summable_iff_not_tendsto_nat_atTop_of_nonneg (fun j => (step_positive j).le),not_not]
  simp only [step,Finset.sum_range_sub]
  simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-level 0) level_top

theorem zero_limit {F : ℕ → ℝ} {L : ℝ} (h : Tendsto F atTop (𝓝 L))
    {g : ℕ → ℝ} (hg : Summable g) (hu : ∀ᶠ n in atTop, step n * ‖F n‖ ≤ g n) :
    L = 0 := by
  by_contra hn
  have hp := half_pos (norm_pos_iff.mpr hn)
  apply nonsummable
  refine Summable.of_norm_bounded_eventually (hg.div_const (‖L‖ / 2)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hu,h.norm.eventually (lt_mem_nhds
    (half_lt_self (norm_pos_iff.mpr hn)))] with n hh ht
  rw [Real.norm_of_nonneg (step_positive n).le,le_div_iff₀ hp]
  exact (mul_le_mul_of_nonneg_left (le_of_lt ht) (step_positive n).le).trans hh

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli
