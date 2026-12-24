import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMetricTruncation

/-! Smooth global metrics eventually coincide with the full interior germ. -/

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


variable {hr} (H : Height hr)
    {L : OpenComplexLineFrames (diagram (comparisons hr))}
    (M : Hermitian.Metric L) (N : Hermitian.Metric (SmoothCurves.line hr L))
local notation "G" => diagram (comparisons hr)
local notation "c₀" => complexify d₀

def truncateMetric (j : ℕ) : Hermitian.Metric L where
  normSq i z := M.normSq i z * Real.exp (logTruncation H M N j i z)
  positive i z hz := mul_pos (M.positive i z hz) (Real.exp_pos _)
  smooth i z hz := (M.smooth i z hz).mul
    (truncation_smooth H M N j i hz).exp.contDiffWithinAt
  compatible a z hz := by
    rw [M.compatible a z hz, mul_assoc]
    exact congrArg (fun t => Complex.normSq (L.changeFrame a z) *
      (M.normSq a.j (a.branch.change z) * Real.exp t)) (truncation_change H M N j a hz)

theorem truncate_agrees (i : Idx) {z : Model d₀} (hz : z ∈ valid hr i) :
    ∀ᶠ j in atTop, (truncateMetric H M N j).normSq i =ᶠ[𝓝 z] N.normSq i := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (H.value i ((c₀).symm z) + 1))] with j hj
  have ht : H.value i ((c₀).symm z) < j - 1 := lt_sub_iff_add_lt.mpr hj
  have hu := ((H.smooth i).contDiffAt ((smooth_open hr i).mem_nhds hz)).comp z
    (c₀).symm.contDiff.contDiffAt
  filter_upwards [(valid_open hr i).mem_nhds hz, hu.continuousAt.eventually
    (gt_mem_nhds ht)] with w hw hc
  have he : 1 ≤ j - H.value i ((c₀).symm w) := by
    change H.value i ((c₀).symm w) < j - 1 at hc
    linarith
  change M.normSq i w * Real.exp (logTruncation H M N j i w) = N.normSq i w
  have hm := M.positive i w (valid_sub hr i hw)
  rw [logTruncation, indicator_of_mem hw, Real.smoothTransition.one_of_one_le he, one_mul,
    Real.exp_sub, Real.exp_log (N.positive i w hw), Real.exp_log hm]
  field_simp

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
