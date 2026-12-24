import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFromExtension

/-! Smooth fibres determine every continuous extension at the boundary. -/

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

namespace Extension

local notation "d" => WP.dimension g n
local notation "I" => Index (families hr)

variable {i : Index (families hr)} {x : Model (WP.dimension g n)}

theorem eq_at {f h : Model d → ℝ} (hf : ContinuousAt f x) (hh : ContinuousAt h x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ (domains hr i).coordinates.domain ∧
      (Smooth ((domains hr).curve i y).prestable.projection → f y = h y)) :
    f x = h x := by
  apply tendsto_nhds_unique_of_frequently_eq hf.tendsto hh.tendsto
  intro hn
  let q := complexify d
  have ht : Tendsto q (𝓝 (q.symm x)) (𝓝 x) :=
    by simpa only [q.apply_symm_apply] using (q.continuous.tendsto (q.symm x))
  have hu : {t | ¬ (q t ∈ (domains hr i).coordinates.domain →
        Smooth ((domains hr).curve i (q t)).prestable.projection)} ∈ 𝓝 (q.symm x) := by
    filter_upwards [ht.eventually he,ht.eventually hn] with t he' hn' hs
    exact hn' (he'.2 (hs he'.1))
  exact (Measure.measure_pos_of_mem_nhds (μ := volume) hu).ne' (ae_iff.mp (ae_curve hr i))

end Extension
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
