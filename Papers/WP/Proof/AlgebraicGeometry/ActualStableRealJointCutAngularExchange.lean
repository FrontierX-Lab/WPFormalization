import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakPush

/-! Localize a single curvature factor in a mixed volume by finite interpolation. -/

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



theorem exchange_rule {x : E} {μ χ ν : E → ℝ} {M : Set E} {f : ℝ → ℝ}
    (hx : M ∈ 𝓝 x) (hμ : ContDiffAt ℝ 1 μ x) (hν : ContDiffAt ℝ 1 ν x)
    (hχ : ContDiffAt ℝ 1 χ x) (hf : ContDiff ℝ 1 f) (Q B : Alt d 2) (θ : Alt d 1)
    (h : boundaryFlux Q B θ (fderiv ℝ χ x) = 0) :
    boundaryFlux Q B θ (fderiv ℝ
      (M.indicator (fun y => ν y * χ y) - M.indicator (fun y => f (μ y) * χ y)) x) =
      χ x * boundaryFlux Q B θ (fderiv ℝ ν x) -
        deriv f (μ x) * χ x * boundaryFlux Q B θ (fderiv ℝ μ x) := by
  have h₁ := level_rule hx hν hχ (contDiff_id (𝕜 := ℝ)) Q B θ h
  rw [deriv_id,one_mul] at h₁
  have hv : DifferentiableAt ℝ (M.indicator (fun y => ν y * χ y)) x := by
    refine ((hν.mul hχ).differentiableAt one_ne_zero).congr_of_eventuallyEq ?_
    filter_upwards [hx] with y hy using indicator_of_mem hy _
  have ht : DifferentiableAt ℝ (M.indicator (fun y => f (μ y) * χ y)) x := by
    refine (((hf.contDiffAt.comp x hμ).mul hχ).differentiableAt
      one_ne_zero).congr_of_eventuallyEq ?_
    filter_upwards [hx] with y hy using indicator_of_mem hy _
  rw [fderiv_sub hv ht,eq_sub_iff_add_eq,← level_rule hx hμ hχ hf Q B θ h,
    ← boundary_add,sub_add_cancel]
  exact h₁

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
