import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryConcave

/-! A bounded local potential controls the energy of one holomorphic parameter. -/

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

namespace Poincare

variable {d : ℕ}
local notation "E" => RealModel d

open ComplexEtale.Crossing

open Pieces.Moving.FibreIntegral SmoothCurves
local notation "J" => SmoothCurves.rotation d
local notation "c" => complexify d
variable {x : RealModel d} {f : Model d → ℂ}

theorem cap_trace (hf : AnalyticAt ℂ f (c x)) (hz : f (c x) ∈ disk) (u : E) :
    dir u (dir u (cap ∘ logDepth f)) x + dir (J u) (dir (J u) (cap ∘ logDepth f)) x ≤
      -(‖fderiv ℝ (f ∘ c) x u‖ / wide (f (c x))) ^ 2 := by
  have hn := Complex.normSq_pos.mp hz.1
  have hr : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (logDepth f) y := by
    filter_upwards [(complexify d).continuousAt.eventually hf.eventually_analyticAt,
      (hf.continuousAt.comp (complexify d).continuousAt).eventually_ne hn] with y hy hy'
    exact logDepth_smooth hy hy'
  have ht : 1 < logDepth f x := by rw [logDepth_eq]; exact depth_gt hz
  rw [cap_dir_two hr ht,cap_dir_two hr ht,add_add_add_comm,← mul_add,← mul_add,
    logDepth_trace hf hn, mul_zero, add_zero, logDepth_square hf hn]
  refine (mul_le_mul_of_nonneg_right (capSecond_le ht) (by positivity)).trans ?_
  let t := logDepth f x
  let a := ‖f (c x)‖
  let b := ‖fderiv ℝ (f ∘ c) x u‖
  have ha : 0 < a := norm_pos_iff.mpr hn
  have hp : 0 < t := zero_lt_one.trans ht
  have hc : 0 < ceiling t := ceiling_pos ht
  have he : wide (f (c x)) = a * t * ceiling t := by
    rw [wide, width, ← logDepth_eq]
    rfl
  rw [he]
  change -1 / (t * ceiling t)^2 * (4 * b^2 / a^2) ≤ -(b / (a * t * ceiling t)) ^ 2
  field_simp
  linarith [sq_nonneg b]

end Poincare
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
