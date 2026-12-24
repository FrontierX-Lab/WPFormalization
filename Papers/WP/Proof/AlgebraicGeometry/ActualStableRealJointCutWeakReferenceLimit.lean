import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakStripMass

/-! Strip limits with a nonzero endpoint coefficient. -/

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


theorem average_limit (hp : Continuous p) :
    Tendsto (fun s => averageOn s p (2 * s)) (𝓝[>] 0) (𝓝 (p 0)) := by
  have h := (average_small (p := fun x => p x - p 0) (hp.sub continuous_const)
    (sub_self _)).add_const (p 0)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  have hd := (contDiff_one_iff_deriv.mp (rise_smooth s)).2
  simp only [averageOn, mul_sub]
  have h₁ : Continuous (fun x => deriv (rise s) x * p x) := hd.mul hp
  have h₂ : Continuous (fun x => deriv (rise s) x * p 0) := hd.mul continuous_const
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, rise_mass hs, one_mul, sub_add_cancel]

theorem NullDerivative.strip_limit {F : Fin N → E → ℝ} (h : NullDerivative r μ F)
    (hm : ∀ k, Measurable (μ k)) (hr : 0 < r) {p : ℝ → ℝ}
    (hp : Continuous p) :
    (∀ᶠ s in 𝓝[>] 0, ∀ k, Integrable
      (fun y => deriv (rise s) (μ k y) * p (μ k y) * F k y)) ∧
    Tendsto (fun s => ∑ k, ∫ y, deriv (rise s) (μ k y) * p (μ k y) * F k y)
      (𝓝[>] 0) (𝓝 (p 0 * stripMass r μ F)) := by
  let t := r / 8
  have ht : ∀ᶠ s in 𝓝[>] 0, 0 < s ∧ s ≤ t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show 0 < t by unfold t; positivity))] with s hs hh using
        ⟨hs, le_of_lt hh⟩
  have hc : 4 * t < r := by unfold t; linarith
  refine ⟨ht.mono fun s hs => (h.average hm hp hs.1 hs.2 hc).1, ?_⟩
  have hl := (average_limit hp).mul_const (∑ k, ∫ y, deriv (rise t) (μ k y) * F k y)
  exact hl.congr' (ht.mono fun s hs => (h.average hm hp hs.1 hs.2 hc).2.symm)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
