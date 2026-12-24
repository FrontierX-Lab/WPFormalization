import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDropTests
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDeterminant
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativeCollision

/-! The precise zero set and the pulled determinant on the chosen atlas. -/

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


theorem section_zero (t : Fin n) (i : Index (families hr₁))
    (z : RealModel (WP.dimension g (n + 1))) (hz : z ∈ (realDiagram S₀).chart i) :
    (sectionAt hr t).coord i z = 0 ↔
      Projection.collides (Clutch.Contract.stableSystem hr) (source hr) i t
        (complexify (WP.dimension g (n + 1)) z) :=
  Projection.zero_iff hr (forget hr) i t hz

theorem log_matches : (markedProjection hr).map.Matches (detReal R₀ (frames hr)) :=
  Projection.matches_log (forget hr) R₀ S₀ (frames hr)

abbrev logComparison := OpenComplexLineFrameIso (detReal S₀ (logFrames hr))
  ((log_matches hr).line.tensor (markedLine S₀ 0))

def logIso (e : logComparison hr) : LogIso T₀ (frames hr) (logFrames hr) :=
  ⟨log_matches hr,e⟩

set_option maxHeartbeats 1700000 in
-- Resolve the class identity on the actual atlas.
theorem log_pull (e : logComparison hr) :
    (sourceLog hr).inEvenRing =
      (markedProjection hr).map.pull (logarithmicConnection hr).inEvenRing + (C₀ 0).inEvenRing :=
  Descent.logarithmic T₀ C₀ Z₀ (sourceLog hr) (logIso hr e)

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
