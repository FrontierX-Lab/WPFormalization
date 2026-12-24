import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakNormals

/-! A second cutoff around the distinguished moment on the smooth locus. -/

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


def rim (M : Set E) (μ χ : E → ℝ) (s : ℝ) : E → ℝ :=
  M.indicator (fun y => rise s (μ y) * χ y)

variable {M D : Set (RealModel d)} {μ χ : RealModel d → ℝ}
    {x : RealModel d} {s r : ℝ}

theorem rim_off (hs : 0 < s)
    (h : ∀ᶠ y in 𝓝 x, y ∈ M → s < μ y → χ y = 0) :
    rim M μ χ s =ᶠ[𝓝 x] 0 := by
  filter_upwards [h] with y hy
  by_cases hm : y ∈ M
  · rw [rim, indicator_of_mem hm, Pi.zero_apply]
    rcases le_or_gt (μ y) s with hh | hh
    · rw [rise_left hs hh, zero_mul]
    rw [hy hm hh, mul_zero]
  exact indicator_of_notMem hm _

theorem rim_far (hs : 0 < s) (hr : 2 * s ≤ r) (hm : M ∈ 𝓝 x)
    (hf : ∀ᶠ y in 𝓝 x, r ≤ μ y) : rim M μ χ s =ᶠ[𝓝 x] χ := by
  filter_upwards [hm, hf] with y hy hh
  rw [rim, indicator_of_mem hy, rise_right hs (hr.trans hh), one_mul]

theorem rim_smooth (hs : 0 < s) (hr : 2 * s ≤ r) (hm : M ∈ 𝓝 x)
    (hf : (x ∈ D ∧ ContDiffAt ℝ 1 μ x) ∨ (x ∉ D ∧ ∀ᶠ y in 𝓝 x, r ≤ μ y))
    (hχ : ContDiffAt ℝ 1 χ x) : ContDiffAt ℝ 1 (rim M μ χ s) x := by
  rcases hf with ⟨_, hμ⟩ | ⟨_, hh⟩
  · refine (((rise_smooth s).contDiffAt.comp x hμ).mul hχ).congr_of_eventuallyEq ?_
    filter_upwards [hm] with y hy using indicator_of_mem hy _
  exact hχ.congr_of_eventuallyEq (rim_far hs hr hm hh)

theorem rim_normal (hs : 0 < s) (hr : 2 * s ≤ r) (hm : M ∈ 𝓝 x)
    (hf : (x ∈ D ∧ ContDiffAt ℝ 1 μ x) ∨ (x ∉ D ∧ ∀ᶠ y in 𝓝 x, r ≤ μ y))
    (hχ : ContDiffAt ℝ 1 χ x) (Q A : E → Alt d 2) (η : E → Alt d 1)
    (h : flux (Q x) (A x) (η x) (fderiv ℝ χ x) = 0) (w : E → ℝ) :
    w x * normal Q η A (rim M μ χ s) x =
      deriv (rise s) (μ x) * stripWeight D μ χ w Q (Q + A) η x +
      rise s (μ x) * (w x * χ x * (liouville (Q x + A x) - liouville (Q x))) := by
  have hc : boundaryFlux (Q x) ((Q + A) x) (η x) (fderiv ℝ χ x) = 0 := by
    rw [boundaryFlux, Pi.add_apply, add_sub_cancel_left]
    exact h
  rw [normal, show rim M μ χ s x = _ from indicator_of_mem (mem_of_mem_nhds hm) _]
  rcases hf with ⟨hd, hμ⟩ | ⟨hd, hh⟩
  · have he := level_rule hm hμ hχ (rise_smooth s) _ _ _ hc
    rw [boundaryFlux, Pi.add_apply, add_sub_cancel_left] at he
    rw [rim, he, stripWeight, indicator_of_mem hd, boundaryFlux, Pi.add_apply, add_sub_cancel_left]
    simp only [boundaryFlux, add_sub_cancel_left]
    ring
  rw [(rim_far hs hr hm hh).fderiv_eq, h, stripWeight, indicator_of_notMem hd]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
