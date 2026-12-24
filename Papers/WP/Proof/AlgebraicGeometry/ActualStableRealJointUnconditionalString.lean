import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDiskRead
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDropLogarithmic

/-! String on the actual compactified spaces and the remaining two forgetful tests. -/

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



theorem by_two_tests
    (hd : onSmooth hr (C₀ 0).curvature (2 * (g : ℝ) - 2 + n))
    (hq : SquareTest T₀ U₀ V₀ C₀ Z₀) : GermForgetful g n :=
  criterion hr (alongZeros hr) (canonicalLogIso hr)
    (exceptional_degree hr) (degree_on_smooth hr (C₀ 0) _ hd) hq

end Drop

open Drop

attribute [local instance] finiteType

theorem geometricPsi_string (g : ℕ) (d : List ℤ) (h : WP.Stable g d.length) :
    geometricPsi g (0 :: d) = ∑ j ∈ Finset.range d.length, geometricPsi g (d.set j (d[j]! - 1)) :=
  geometric_string d (markedProjection h) (baseCover h) (cover h)
    (connections h) (sourceConnections h) (divisors h (alongZeros h))
    (atlas h) (atlas (stable_succ h)) h (exceptional_degree h)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
