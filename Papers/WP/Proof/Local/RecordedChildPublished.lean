import Papers.WP.Proof.Local.RecordedForestHeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalPublishedHeight

/-! The original strict contour with angle zero has the published
height limit, with the original Bessel normalization. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter MeasureTheory
open scoped Topology unitInterval

namespace WP.V5.Brownian.BC.FiniteForestCoding
open Common OrdinaryOffspring SelectedChildJoint WP.V5.Brownian.TangentCoding

local instance : MeasurableSpace C(I, ℝ) := borel _
local instance : BorelSpace C(I, ℝ) := ⟨rfl⟩

theorem original_strict_contour_height_weak_limit :
    Tendsto (fun k : ℕ => (strictFiniteBCTreeProbability (k + 1) (Nat.succ_pos k)).map
      (fun t => finiteNormalizedContourHeight t.val)) atTop
      (𝓝 (normalizedExcursionRadialBridgeLaw.map physicalScale)) := by
  apply strictHeight_from_half
  exact originalHalfTypePhysicalContourHeight_published_weak_limit

end WP.V5.Brownian.BC.FiniteForestCoding
