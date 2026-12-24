import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNDefining

/-! Existence of an invariant smooth height on the moduli of smooth curves. -/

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


namespace Defining

variable {m : ℕ} (W : (domains hr).FiniteCover m)

def height : Height hr where
  value i x := (value hr W i x)⁻¹
  smooth i := ((smooth hr W i).mono (fun _ h => h.1)).inv fun _ h =>
    (positive hr W i h).ne'
  invariant a x hx _ := congrArg Inv.inv (invariant hr W a x hx)
  diverges i x hx h t := by
    have h₁ := (smooth hr W i).continuousOn.continuousAt
      (((charts hr).C.chartOpen i).mem_nhds hx)
    let r := |t| + 1
    have hr₀ : 0 < r := by unfold r; positivity
    have h₂ : value hr W i x < r⁻¹ := by rw [vanish hr W i hx h]; positivity
    filter_upwards [h₁.eventually (gt_mem_nhds h₂)] with z hz hs
    have h₃ := inv_anti₀ (positive hr W i hs) (show value hr W i z ≤ r⁻¹ from le_of_lt hz)
    rw [inv_inv] at h₃
    exact (show t ≤ r by unfold r; linarith [le_abs_self t]).trans h₃

end Defining

/-- No analytic input is needed to make invariant cutoffs on the original atlas. -/
def canonicalHeight : Height hr := by
  let _ := finiteType hr
  let _ := actual_compact hr
  exact Defining.height hr (Pieces.compactCover (comparisons hr))
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
