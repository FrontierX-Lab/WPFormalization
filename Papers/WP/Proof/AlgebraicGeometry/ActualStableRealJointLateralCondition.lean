import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedLateral

/-! Local two-form identification suffices for the forgetful square. -/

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


def lateralCondition : Prop :=
  ∀ j x, let u := (baseCover hr).normalized R₀ j
    0 < u.realWeight x →
    ∀ _hs : Smooth (targetCurve hr j x).prestable.projection,
    let I := u.target
    ∃ y, ∃ hy, (changeMap R₀).onChart I x ∈ (W.patch ((changeMap R₀).onIndex I) y hy).domain ∧
    ∃ H : Symbol (T.value ((changeMap R₀).onIndex I) y hy) ((changeMap R₀).onChart I x),
    ∃ (S : Forget.Fibre.System (forget hr) (targetCurve hr j x)) (e : Fin S.size ≃ H.Index),
    Mixed.lateralTest S H e (b 0).curvature



def positiveLateral : Prop :=
  0 < WP.dimension g n →
    ∃ (A : Windows (frames hr)) (t : Localized A) (c : Connections (arrows hr)),
      lateralCondition hr t c

theorem frames_of_lateral (h : positiveLateral hr) : positiveFrames hr := by
  intro hd
  obtain ⟨A,t,c,hc⟩ := h hd
  refine ⟨A,t,c,?_⟩
  intro j x u hp hs
  obtain ⟨y,hy,hq,H,S,e,he⟩ := hc j x hp hs
  exact ⟨y,hy,hq,H,S,e,Mixed.frame_of_lateral S H e _ he⟩

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
