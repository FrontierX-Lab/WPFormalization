import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMovingCurvature
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDisplayFrames

/-! Use the specific marked Hermitian connection and its actual moving curvature. -/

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

variable {W : NormalWindows (frames hr)} (T : DisplayAtlas W)

def freshDisks : Prop :=
  ∀ j x, let u := (baseCover hr).normalized R₀ j
    0 < u.realWeight x →
    ∀ _hs : Smooth (targetCurve hr j x).prestable.projection,
    let p := complexify (WP.dimension g n) x
    ∃ (hx : p ∈ (domains hr u.target).coordinates.domain)
      (S : Forget.Fibre.System (forget hr) (targetCurve hr j x))
      (f : Relative.Field (movingCover S hx))
      (t : Relative.Field (movingCover S hx)),
      let K := freshCurvature S hx
      (movingCover S hx).Separate f K t ∧
      (∀ᶠ z in 𝓝 p, Nonempty (Match ((T.region u.target p hx).disk.slice z)
        ((Display.full f K t).slice z))) ∧ lateralEquation S hx K (sourceConnections hr 0).curvature

def freshTests : Prop :=
  0 < WP.dimension g n →
    ∃ A : DisplayAtlas (actualWindows (frames hr) hr), freshDisks hr A

theorem diskTests_of_fresh (h : freshTests hr) : diskTests hr := by
  intro hd
  obtain ⟨A,H⟩ := h hd
  refine ⟨A,sourceConnections hr,?_⟩
  intro j x u hp hs
  obtain ⟨hx,S,f,t,hft⟩ := H j x hp hs
  exact ⟨hx,S,f,freshCurvature S hx,t,hft⟩
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
