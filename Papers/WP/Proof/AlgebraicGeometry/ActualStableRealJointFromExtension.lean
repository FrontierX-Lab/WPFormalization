import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNormColumn

/-! The germ forgetful identity from extension across the nodal locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)

open Forget Pieces Forget.Descent
open Collision (stable_succ dimension_succ markedLine)
open Collision.FibrePatch
namespace Drop

local notation "hr₁" => stable_succ hr

attribute [local instance] finiteType
local notation "R₀" => comparisons hr
local notation "S₀" => arrows hr
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

open MeasureTheory
local notation "T₀" => markedProjection hr
local notation "D₀" => dimension_succ hr
local notation "C₀" => sourceConnections hr
local notation "Z₀" => logarithmicConnection hr

local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "D" => subdivision D₀ U₀ V₀ (regular hr)

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative AtlasUnion WP.External.TopPairing
open Moving.FibreIntegral.Relative.Density Forget.Fibre.System

set_option maxHeartbeats 900000 in
-- Elaborate the mixed comparison over both diagrams of the forgetful map.
theorem from_extension (μ : SourceMetric hr) (M : BaseMetric hr)
    (h : ExtendsNorm hr μ M) : GermForgetful g n := by
  let b := induced hr μ
  apply from_square hr
  apply (Descent.square_change (A := frames hr) T₀ U₀ V₀ C₀ b Z₀ (detChern R₀ (frames hr) M)).mpr
  apply (selected_aligned (regular hr) D₀ U₀ V₀).of_mixed
    (F := T₀) (hr := hr) (selected_oriented (regular hr) D₀ U₀ V₀) b (detChern R₀ (frames hr) M) _
    ⟨(detChern R₀ (frames hr) M).curvature, (detChern R₀ (frames hr) M).differential_curvature⟩
    (Collision.FibreCharts.square_form S₀ (b 0)) rfl
  intro j
  let u := (baseCover hr).normalized R₀ j
  filter_upwards [ae_curve hr u.target] with x hx
  by_cases hz : u.realWeight x = 0
  · obtain ⟨hm,he⟩ := mixed_zero hr j x
      ((realDiagram S₀).wedge (b 0).curvature (b 0).curvature) hz
    exact ⟨hm,fun i l => (he i l).trans (by
      rw [show ((baseCover hr).normalized R₀ j).realWeight x = 0 from hz,zero_mul])⟩
  have hp : 0 < u.realWeight x := lt_of_le_of_ne (u.nonneg _) (Ne.symm hz)
  have ha : x ∈ (realDiagram R₀).chart u.target := u.inside (u.supportReal hz)
  obtain ⟨hm,he⟩ := norm_column hr μ M h j x hp (hx ha)
  refine ⟨raw_integral (regular hr) D₀ U₀ V₀ _ j x hm,fun i l => ?_⟩
  rw [column_entries (regular hr) D₀ U₀ V₀]
  exact congrArg (fun t => u.realWeight x * t) (he i l)

def ExtensionTest : Prop :=
  0 < WP.dimension g n → ∃ (μ : SourceMetric hr) (M : BaseMetric hr), ExtendsNorm hr μ M

theorem of_extension_test (h : ExtensionTest hr) : GermForgetful g n := by
  rcases Nat.eq_zero_or_pos (WP.dimension g n) with hd|hd
  · exact zero_dimension hr hd
  obtain ⟨μ,M,hM⟩ := h hd
  exact from_extension hr μ M hM

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
