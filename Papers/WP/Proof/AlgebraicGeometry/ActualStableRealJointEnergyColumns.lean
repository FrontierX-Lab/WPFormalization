import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFreshCompatibility
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDisplayFrames

/-! Reduce the forgetful column to two scalar fields and the local energy comparison. -/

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

def energyDisks : Prop :=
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
        ((Display.full f K t).slice z)))

theorem local_of_energy (h : energyDisks hr T) :
    localTest hr T.localized (sourceConnections hr) := by
  intro j x u hp hs
  let p := complexify (WP.dimension g n) x
  obtain ⟨hx,S,f,t,hsep,he⟩ := h j x hp hs
  let Y := T.matched hx f (freshCurvature S hx) t hsep he
  refine ⟨p,hx,T.small.contains u.target p hx,Y,S,Equiv.refl _,?_⟩
  exact Mixed.fresh_compatible S Y (Equiv.refl _) hx
    (fun r z => (moving_weight S hx r z).symm) (fun _ _ => rfl)

def energyTests : Prop :=
  0 < WP.dimension g n →
    ∃ (W : NormalWindows (frames hr)) (A : DisplayAtlas W), energyDisks hr A

theorem energy_columns (h : energyTests hr) : positiveColumn hr := by
  intro hd
  obtain ⟨W,A,hA⟩ := h hd
  exact ⟨A.small.windows,A.localized,sourceConnections hr,
    column_of_local hr _ _ (local_of_energy hr A hA)⟩
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
