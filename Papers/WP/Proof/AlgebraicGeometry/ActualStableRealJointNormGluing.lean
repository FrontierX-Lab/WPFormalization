import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNormNear

/-! Uniqueness and gluing of smooth positive extensions inside one chart. -/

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

variable (μ : SourceMetric hr) {V : NormalWindows (frames hr)} (hV : AdaptedWindows V)

variable (h : AcrossNodes hr μ hV)

def value (i : I) (x : Model d) : ℝ := by
  classical
  exact if hx : x ∈ (domains hr i).coordinates.domain then
    (all_centres hr μ hV h i x hx).choose x else 1

theorem value_at (hx : x ∈ (domains hr i).coordinates.domain) :
    0 < value hr μ hV h i x ∧ (∀ _ : Smooth ((domains hr).curve i x).prestable.projection,
      value hr μ hV h i x = smoothNorm R₀ hx D₀ (atlas hr) (atlas hr₁) μ
        (forget hr) hV.geometric) := by
  rw [value,dite_eq_left hx]
  obtain ⟨hp,hf⟩ := (all_centres hr μ hV h i x hx).choose_spec
  obtain ⟨_,_,he⟩ := hf.self_of_nhds
  exact ⟨hp,he⟩

theorem coincides {f : Model d → ℝ} (hf : Agrees hr μ hV i x f) :
    value hr μ hV h i =ᶠ[𝓝 x] f := by
  filter_upwards [eventually_eventually_nhds.mpr hf] with y hy
  obtain ⟨hs,hd,_⟩ := hy.self_of_nhds
  rw [value,dite_eq_left hd]
  have hu := (all_centres hr μ hV h i y hd).choose_spec.2
  apply eq_at hr (i := i) hu.self_of_nhds.1.continuousAt hs.continuousAt
  filter_upwards [hu,hy] with z hz hq
  obtain ⟨_,h₁,he⟩ := hz
  obtain ⟨_,_,hg⟩ := hq
  exact ⟨h₁,fun hs' => (he hs').trans (hg hs').symm⟩

theorem smooth_at (hx : x ∈ (domains hr i).coordinates.domain) :
    ContDiffAt ℝ ∞ (value hr μ hV h i) x := by
  obtain ⟨f,_,hf⟩ := all_centres hr μ hV h i x hx
  exact hf.self_of_nhds.1.congr_of_eventuallyEq (coincides hr μ hV h hf)

end Extension
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
