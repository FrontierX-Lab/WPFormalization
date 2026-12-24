import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinFill

/-! Closed half-rings in a genuine plumbing coordinate, with both circular edges retained. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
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
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

open scoped Real
open Forget.Fibre Physical.Liouville Surface WP.Geometry.Prestable
local notation "k₀" => Spec (CommRingCat.of ℂ)
open Metric WP.Geometry.ComponentStability
open scoped Manifold

namespace Thin

variable {hr} (μ : SourceMetric hr) (U : UniformizesCurves hr)
    (R : StableMarkedCurveFamily k₀ g n) [Smooth R.prestable.projection]
    (S : Forget.Fibre.System (forget hr) R) (k : Fin S.size)
local notation "Dₖ" => System.disk S k
local notation "Wₖ" => System.weight S k k
open Moving.FibreIntegral

open Relative

def ringSet (r : ℝ) (p : ℂ) := closedBall (0 : ℂ) r ∩ {w : ℂ | ‖p‖ ≤ r * ‖w‖}

theorem ringSet_compact (r : ℝ) (p : ℂ) : IsCompact (ringSet r p) :=
  (isCompact_closedBall (0 : ℂ) r).inter_right (isClosed_le continuous_const
    (continuous_const.mul continuous_norm))

theorem ringSet_ne_zero {r : ℝ} {p w : ℂ} (hr : 0 < r) (hw : w ∈ ringSet r p)
    (hb : ringSet r p ∉ 𝓝 w) : w ≠ 0 := by
  rintro rfl
  have h : ‖p‖ ≤ r * ‖(0 : ℂ)‖ := hw.2
  rw [norm_zero,mul_zero] at h
  exact hb (mem_of_superset (closedBall_mem_nhds _ hr) fun u hu =>
    ⟨hu,h.trans (mul_nonneg hr.le (norm_nonneg u))⟩)

theorem ringSet_edges {r : ℝ} {p w : ℂ} (hr : 0 < r) (hw : w ∈ ringSet r p)
    (hb : ringSet r p ∉ 𝓝 w) : ‖w‖ = r ∨ ‖p / w‖ = r := by
  have h₁ := mem_closedBall_zero_iff.mp hw.1
  have h₂ : ‖p‖ ≤ r * ‖w‖ := hw.2
  rcases h₁.eq_or_lt with h|h
  · exact Or.inl h
  rcases h₂.eq_or_lt with e|e
  · right
    rw [norm_div,e,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (ringSet_ne_zero hr hw hb))]
  exfalso
  apply hb
  have hm := (isOpen_lt (continuous_const (y := ‖p‖))
    ((continuous_const (y := r)).mul continuous_norm)).mem_nhds (x := w) e
  exact inter_mem (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr h))
    ball_subset_closedBall) (mem_of_superset hm fun u ht => (show ‖p‖ < r * ‖u‖ from ht).le)

theorem edge_width {r : ℝ} {p w t : ℂ} (hr : 0 < r) (hw : w ∈ ringSet r p)
    (hne : w ≠ 0) (ht : t ∈ ball (0 : ℂ) 1) :
    annular (r * Real.exp 1) p (w * Complex.exp t) := by
  have h₁ := mem_closedBall_zero_iff.mp hw.1
  have h₂ : ‖p / w‖ ≤ r := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hne)]
    exact hw.2
  have he (x y : ℂ) (hx : ‖x‖ ≤ r) (hy : ‖y‖ < 1) :
      ‖x * Complex.exp y‖ < r * Real.exp 1 := by
    rw [norm_mul,Complex.norm_exp]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hx
      (Real.exp_lt_exp.mpr ((Complex.re_le_norm _).trans_lt hy)) (Real.exp_pos _).le hr
  rw [mem_ball_zero_iff] at ht
  refine ⟨mul_ne_zero hne (Complex.exp_ne_zero _),he w t h₁ ht,?_⟩
  rw [div_mul_eq_div_div,div_eq_mul_inv (p / w),← Complex.exp_neg]
  exact he _ _ h₂ (by rwa [norm_neg])

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
