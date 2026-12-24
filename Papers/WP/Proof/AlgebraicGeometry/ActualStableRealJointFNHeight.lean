import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNTruncation

/-! Uniform derivative control of the translated smooth cutoffs in arbitrary frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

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

namespace Gauge

variable {hr} (G : Gauge hr)

theorem transition_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ Real.smoothTransition x‖ ≤ C := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hs.continuous_fderiv (by simp)).continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro x
  by_cases h : x ∈ Icc (0 : ℝ) 1
  · exact (hB x h).trans (le_max_right _ _)
  have hz : fderiv ℝ Real.smoothTransition x = 0 := by
    rcases lt_or_ge x 0 with h₁ | h₁
    · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [gt_mem_nhds h₁] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [he.fderiv_eq, fderiv_const_apply]
    have h₂ : 1 < x := lt_of_not_ge fun he => h ⟨h₁,he⟩
    have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [lt_mem_nhds h₂] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [he.fderiv_eq, fderiv_const_apply]
  rw [hz,norm_zero]
  exact le_max_left _ _

theorem weight_derivative {C : ℝ} (hc : ∀ x, ‖fderiv ℝ Real.smoothTransition x‖ ≤ C)
    (j : ℕ) (i : Idx) {x : V} (hx : x ∈ smoothOpen hr i) (A : V →L[ℝ] V) :
    ‖(fderiv ℝ (G.weight j i) x).comp A‖ ≤ C * ‖(fderiv ℝ (G.height i) x).comp A‖ := by
  have hm := ((G.height_smooth i).contDiffAt
    ((smooth_open hr i).mem_nhds hx)).differentiableAt (by simp)
  let t (z : V) := (j : ℝ) - G.height i z
  have ht : HasFDerivAt t (-fderiv ℝ (G.height i) x) x := hm.hasFDerivAt.const_sub _
  have hs := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (t x)
  have he : fderiv ℝ (G.weight j i) x =
      (fderiv ℝ Real.smoothTransition (t x)).comp (-fderiv ℝ (G.height i) x) :=
    (hs.hasFDerivAt.comp x ht).fderiv
  rw [he,ContinuousLinearMap.comp_assoc]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.neg_comp,norm_neg]
  exact mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _)

end Gauge

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
