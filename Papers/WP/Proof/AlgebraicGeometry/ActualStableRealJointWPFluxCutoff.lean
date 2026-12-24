import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuffInput

/-! Compactly supported smooth truncations inside the regular locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Boundary

variable {hr} (G : Gauge hr) (i : Index (families hr))
  {χ : RealModel (WP.dimension g n) → ℝ} {x : RealModel (WP.dimension g n)}

def cutoff (χ : V → ℝ) (j : ℕ) (x : V) : ℝ :=
  χ x * (smoothOpen hr i).indicator (G.weight j i) x

theorem cutoff_support (j : ℕ) : tsupport (cutoff G i χ j) ⊆ tsupport χ :=
  closure_mono fun _ hx => left_ne_zero_of_mul hx

theorem cutoff_region (hχ : tsupport χ ⊆ (charts hr).C.chart i) (j : ℕ) :
    tsupport (cutoff G i χ j) ⊆ smoothOpen hr i := by
  intro x hx
  by_contra hp
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
  filter_upwards [G.diverges i x (hχ (cutoff_support G i j hx)) hp j] with y hy
  by_cases he : y ∈ smoothOpen hr i
  · simp only [cutoff, indicator_of_mem he, Gauge.weight,
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (hy he)), mul_zero, Pi.zero_apply]
  simp [cutoff, he]

theorem cutoff_near (j : ℕ) (hx : x ∈ smoothOpen hr i) :
    cutoff G i χ j =ᶠ[𝓝 x] fun y => χ y * G.weight j i y := by
  filter_upwards [(smooth_open hr i).mem_nhds hx] with y hy
  rw [cutoff, indicator_of_mem hy]

theorem cutoff_smooth (hχ : tsupport χ ⊆ (charts hr).C.chart i) (hd : ContDiff ℝ ∞ χ)
    (j : ℕ) : ContDiff ℝ ∞ (cutoff G i χ j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport (cutoff G i χ j)
  · have he := cutoff_region G i hχ j hx
    exact (hd.contDiffAt.mul ((G.weight_smooth j i).contDiffAt
      ((smooth_open hr i).mem_nhds he))).congr_of_eventuallyEq (cutoff_near G i j he)
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)

theorem cutoff_limit (hx : x ∈ smoothOpen hr i) (h : χ x = 1) :
    ∀ᶠ j in atTop, cutoff G i χ j x = 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop
    (G.height i x + 1))] with j hj
  rw [cutoff, indicator_of_mem hx, h, one_mul, Gauge.weight,
    Real.smoothTransition.one_of_one_le (by linarith)]

theorem cutoff_estimate (hd : ContDiff ℝ ∞ χ) (hχ : ‖χ x‖ ≤ 1) {C : ℝ}
    (hc : ∀ t, ‖fderiv ℝ Real.smoothTransition t‖ ≤ C) (j : ℕ)
    (hx : x ∈ smoothOpen hr i) :
    ‖fderiv ℝ (cutoff G i χ j) x‖ ^ 2 ≤
      2 * ‖fderiv ℝ χ x‖ ^ 2 + 2 * C ^ 2 * ‖fderiv ℝ (G.height i) x‖ ^ 2 := by
  have h := (hd.differentiable (by simp) x).hasFDerivAt.fun_mul
    (((G.weight_smooth j i).contDiffAt
      ((smooth_open hr i).mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  rw [(cutoff_near G i (χ := χ) j hx).fderiv_eq, h.fderiv]
  have hw : ‖G.weight j i x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, Gauge.weight, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hv : ‖fderiv ℝ (G.weight j i) x‖ ≤ C * ‖fderiv ℝ (G.height i) x‖ :=
    G.weight_derivative hc j i hx (ContinuousLinearMap.id ℝ V)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_smul, norm_smul]
  have h₁ := mul_le_mul_of_nonneg_right hχ (norm_nonneg (fderiv ℝ (G.weight j i) x))
  have h₂ := mul_le_mul_of_nonneg_right hw (norm_nonneg (fderiv ℝ χ x))
  rw [one_mul] at h₁ h₂
  refine (pow_le_pow_left₀ (by positivity) (add_le_add (h₁.trans hv) h₂) 2).trans ?_
  linarith only [sq_nonneg (C * ‖fderiv ℝ (G.height i) x‖ - ‖fderiv ℝ χ x‖)]

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
