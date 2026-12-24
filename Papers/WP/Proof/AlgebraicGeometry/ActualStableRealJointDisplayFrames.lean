import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMovingCover

/-! A display comparison on the constructed family cover implies the frame condition. -/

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

variable {W : NormalWindows (frames hr)} (T : DisplayAtlas W) (b : Connections (arrows hr))

def onDisks : Prop :=
  ∀ j x, let u := (baseCover hr).normalized R₀ j
    0 < u.realWeight x →
    ∀ _hs : Smooth (targetCurve hr j x).prestable.projection,
    let p := complexify (WP.dimension g n) x
    ∃ (hx : p ∈ (domains hr u.target).coordinates.domain)
      (S : Forget.Fibre.System (forget hr) (targetCurve hr j x))
      (f : Relative.Field (movingCover S hx)) (K : Curvature (movingCover S hx))
      (t : Relative.Field (movingCover S hx)),
      (movingCover S hx).Separate f K t ∧
      (∀ᶠ z in 𝓝 p, Nonempty (Match ((T.region u.target p hx).disk.slice z)
        ((Display.full f K t).slice z))) ∧ lateralEquation S hx K (b 0).curvature

theorem frames_of_disks (h : onDisks hr T b) : frameCondition hr T.localized b := by
  intro j x u hp hs
  let p := complexify (WP.dimension g n) x
  obtain ⟨hx,S,f,K,t,hsep,hmatch,hK⟩ := h j x hp hs
  let Y := T.matched hx f K t hsep hmatch
  refine ⟨p,hx,T.small.contains u.target p hx,Y,S,Equiv.refl _,?_⟩
  apply Mixed.frame_of_lateral
  exact ⟨fun r z => (moving_weight S hx r z).symm,hK⟩

def diskTests : Prop :=
  0 < WP.dimension g n →
    ∃ (A : DisplayAtlas (actualWindows (frames hr) hr)) (c : Connections (arrows hr)),
      onDisks hr A c

theorem frames_of_disk_tests (h : diskTests hr) : positiveFrames hr := by
  intro hd
  obtain ⟨A,c,H⟩ := h hd
  exact ⟨A.small.windows,A.localized,c,frames_of_disks hr A c H⟩
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
