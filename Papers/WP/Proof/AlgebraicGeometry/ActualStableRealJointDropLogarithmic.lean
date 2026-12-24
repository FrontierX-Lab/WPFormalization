import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalLogarithmicIsomorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDropComparison

/-! The logarithmic determinant comparison and its Chern class for every stable type. -/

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

set_option maxHeartbeats 1500000 in
-- Both frame systems are those already chosen for the actual atlas.
def canonicalLogComparison : logComparison hr :=
  (Deligne.Retained.Normal.logarithmic_iso hr (atlas hr₁) (forget hr)
    R₀ S₀ (frames hr) (logFrames hr)).some

def canonicalLogIso : LogIso T₀ (frames hr) (logFrames hr) :=
  logIso hr (canonicalLogComparison hr)

theorem logarithmic_pull :
    (sourceLog hr).inEvenRing =
      (markedProjection hr).map.pull (logarithmicConnection hr).inEvenRing + (C₀ 0).inEvenRing :=
  log_pull hr (canonicalLogComparison hr)

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
