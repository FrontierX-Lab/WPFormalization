import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNormOverlap

/-! A positive smooth extension near each singular fibre suffices for the forgetful identity. -/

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

def metric : Hermitian.Metric (detLine R₀ (frames hr)) where
  normSq := value hr μ hV h
  positive _ _ hx := (value_at hr μ hV h hx).1
  smooth _ _ hx := (smooth_at hr μ hV h hx).contDiffWithinAt
  compatible b _ hx := overlap hr μ hV h b hx

theorem extends_norm : ExtendsNorm hr μ (metric hr μ hV h) :=
  ⟨V,hV,fun _ _ hx => (value_at hr μ hV h hx).2⟩

def LocalTest : Prop :=
  0 < WP.dimension g n →
    ∃ (m : SourceMetric hr) (W : NormalWindows (frames hr)) (hw : AdaptedWindows W),
      AcrossNodes hr m hw

theorem from_nodes (ht : LocalTest hr) : GermForgetful g n := by
  apply of_extension_test hr
  intro hd
  obtain ⟨m,W,hw,hm⟩ := ht hd
  exact ⟨m,metric hr m hw hm,extends_norm hr m hw hm⟩

end Extension
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
