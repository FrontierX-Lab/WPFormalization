import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSmoothReadings
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointKMZRecursion

/-! The kappa transformation only needs smooth scalar readings at finitely many levels. -/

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

open Forget.Fibre.Passage

variable (μ : SourceMetric hr) {V : NormalWindows (frames hr)}

def ReadingTest : Prop :=
  0 < WP.dimension g n → ∀ μ, FlatAtSites hr (forget hr).nodeLocus μ →
    ∀ (V : NormalWindows (frames hr)), AdaptedWindows V → SmoothReadings hr μ V

theorem transform_of_readings (e : Fin n → ℕ) (he : ∑ i, e i ≤ WP.dimension g n)
    (h : ∀ r, n ≤ r → r < n + (WP.dimension g n - ∑ i, e i) →
      ∀ hs : WP.Stable g r, ReadingTest hs) :
    actualMixed hr (WP.dimension g n - ∑ i, e i) e /
      (WP.dimension g n - ∑ i, e i).factorial = geometricKappaSum g (List.ofFn e) := by
  apply KMZ.transform g n e hr he
  intro r hlo hhi
  have hs : WP.Stable g r := by unfold WP.Stable; omega
  exact of_smooth_readings hs (h r hlo hhi hs)

end Extension
end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
