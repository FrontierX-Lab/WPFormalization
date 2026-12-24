import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointEntrySupport
/-! The selected subdivision and its mixed coefficients on positive smooth fibres. -/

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
variable {W : Windows (frames hr)} (T : Localized W) (b : Connections (arrows hr))

def windowTest : Prop :=
  let β := (realDiagram S₀).wedge (b 0).curvature (b 0).curvature
  ∀ j x, let u := (baseCover hr).normalized R₀ j
    0 < u.realWeight x → Smooth (targetCurve hr j x).prestable.projection →
    mixedAt D₀ V₀ D β j x ∧
    (let I := u.target
     ∃ y, ∃ hy, (changeMap R₀).onChart I x ∈ (W.patch ((changeMap R₀).onIndex I) y hy).domain ∧
     ∃ H : Symbol (T.value ((changeMap R₀).onIndex I) y hy) ((changeMap R₀).onChart I x),
     ∀ i l, entries D₀ V₀ D β j x i l =
       u.realWeight x * H.integral (along R₀ I x i) (along R₀ I x l))

set_option maxHeartbeats 480000 in
-- Identify the wedge via the real diagram and compare with the localized metric.
theorem from_window (ht : windowTest hr T b) : GermForgetful g n := by
  apply from_square hr
  apply (Descent.square_change (A := frames hr) T₀ U₀ V₀ C₀ b Z₀ (T.connection R₀)).mpr
  apply (selected_aligned (regular hr) D₀ U₀ V₀).of_mixed
    (F := T₀) (hr := hr) (selected_oriented (regular hr) D₀ U₀ V₀) b (T.connection R₀) _
    ⟨(T.connection R₀).curvature, (T.connection R₀).differential_curvature⟩
    (Collision.FibreCharts.square_form S₀ (b 0)) rfl
  intro j
  let u := (baseCover hr).normalized R₀ j
  filter_upwards [ae_curve hr u.target] with x hx
  by_cases hz : u.realWeight x = 0
  · obtain ⟨hm,he⟩ := mixed_zero hr j x
      ((realDiagram S₀).wedge (b 0).curvature (b 0).curvature) hz
    exact ⟨hm,fun i l => (he i l).trans (by
      rw [show ((baseCover hr).normalized R₀ j).realWeight x = 0 from hz,zero_mul])⟩
  have hp : 0 < u.realWeight x := lt_of_le_of_ne (u.nonneg _) (Ne.symm hz)
  have ha : x ∈ (realDiagram R₀).chart u.target := u.inside (u.supportReal hz)
  obtain ⟨hm,y,hy,hq,H,he⟩ := ht j x hp (hx ha)
  exact ⟨hm,fun i l => (he i l).trans (congrArg _
    (local_entry R₀ T u.target x ha hy hq H i l).symm)⟩

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
