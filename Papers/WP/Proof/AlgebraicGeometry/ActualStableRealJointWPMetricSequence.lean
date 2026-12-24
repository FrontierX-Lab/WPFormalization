import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMetricUpper
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNCanonicalHeight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNInteriorMetrics

/-! Canonical smoothing sequence for the upper moving cotangent line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

def InteriorSource :=
  Hermitian.Metric (SmoothCurves.line hr₁ (cotangent hr₁ 0))

variable {hr} (N : InteriorSource hr)

def approximation (j : ℕ) : SourceMetric hr :=
  restrictUpper hr (truncateMetric (canonicalHeight hr₁) (L := cotangent hr₁ 0)
    ((cutoffs hr₁).metric R₁ 0) N j)

theorem approximation_agrees (i : J₁) {z : Model d₁} (hz : z ∈ valid hr₁ i) :
    ∀ᶠ j in atTop, (approximation N j).normSq i =ᶠ[𝓝 z] N.normSq i :=
  truncate_agrees (canonicalHeight hr₁) (L := cotangent hr₁ 0)
    ((cutoffs hr₁).metric R₁ 0) N i hz

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
