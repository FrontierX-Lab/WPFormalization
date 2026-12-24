import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointReadingTransform
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWeightedGerm

/-! Uniform smooth heights at the nodes and the full geometric kappa transformation. -/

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

theorem readings_actual : ReadingTest hr := by
  let _ := compact hr
  intro _ m _ V hV l z hz E φ hφ hk h₀
  obtain ⟨B,hB,M,hM,_⟩ := hV l z hz
  exact weighted_germ R₀ hz D₀ (atlas hr) (atlas hr₁) m (forget hr) E hM
    (V.contains l z hz) hφ hk h₀

include hr in
theorem forgetful_actual : GermForgetful g n :=
  of_smooth_readings hr (readings_actual hr)

end Extension
end Drop

theorem geometric_kappa_transform (g n : ℕ) (d : Fin n → ℕ)
    (hs : WP.Stable g n) (hd : ∑ i, d i ≤ WP.dimension g n) :
    actualMixed hs (WP.dimension g n - ∑ i, d i) d /
      (WP.dimension g n - ∑ i, d i).factorial = geometricKappaSum g (List.ofFn d) :=
  Drop.Extension.transform_of_readings hs d hd
    fun _ _ _ h => Drop.Extension.readings_actual h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
