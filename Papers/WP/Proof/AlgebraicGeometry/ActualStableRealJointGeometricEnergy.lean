import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneGeometricWindows
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointEnergyColumns
/-! Choose windows whose four divisors are actual geometric divisors throughout. -/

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
open Moving.FibreIntegral.Relative.Density

def geometricWindows := (Evaluation.geometric_windows (frames hr) hr).choose

theorem geometric_spec : Evaluation.GeometricWindows (geometricWindows hr) :=
  (Evaluation.geometric_windows (frames hr) hr).choose_spec

def chosenEnergy : Prop :=
  0 < WP.dimension g n →
    ∃ A : DisplayAtlas (geometricWindows hr), energyDisks hr A

theorem chosen_columns (h : chosenEnergy hr) : positiveColumn hr := by
  apply energy_columns
  intro hd
  obtain ⟨A,ha⟩ := h hd
  exact ⟨_,A,ha⟩
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
