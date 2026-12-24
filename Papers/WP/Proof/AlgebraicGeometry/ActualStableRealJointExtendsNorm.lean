import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMetricCompatible

import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNormGerm
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNormEntry

/-! Extend the fibrewise determinant metric on the smooth locus. -/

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

def induced (μ : SourceMetric hr) : Connections (arrows hr) :=
  fun i => Fin.cases (motive := fun r =>
    OpenComplexLineConnection (realDiagram S₀) ((realMarked S₀).line r (realFrames S₀ r)))
    (Pieces.chern S₀ 0 μ) (fun k => sourceConnections hr k.succ) i

def BaseMetric (hr : 2 < 2 * g + n) :=
  Hermitian.Metric (detLine (comparisons hr) (frames hr))

def ExtendsNorm (μ : SourceMetric hr) (M : BaseMetric hr) : Prop :=
  ∃ (V : NormalWindows (frames hr)) (h : AdaptedWindows V),
    ∀ i x (hx : x ∈ (domains hr i).coordinates.domain)
      (_ : Smooth ((domains hr).curve i x).prestable.projection),
      Hermitian.Metric.normSq M i x =
        smoothNorm R₀ hx D₀ (atlas hr) (atlas hr₁) μ (forget hr) h.geometric

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
