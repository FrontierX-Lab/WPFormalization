import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFramedEntries
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointEnergyColumns

/-! Local metric germs from geometric frames imply the forgetful column identity. -/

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


variable {W : Windows (frames hr)} (T : Localized W)

def framedDisks : Prop :=
  ∀ j x, let u := (baseCover hr).normalized R₀ j
    0 < u.realWeight x →
    ∀ _hs : Smooth (targetCurve hr j x).prestable.projection,
    let p := complexify (WP.dimension g n) x
    ∃ (hx : p ∈ (domains hr u.target).coordinates.domain)
      (S : Forget.Fibre.System (forget hr) (targetCurve hr j x))
      (A : Curvature (movingCover S hx)) (f t : Relative.Field (movingCover S hx)),
      S.Framed R₀ hx D₀ (atlas hr) (atlas hr₁) (freshMetric hr) A ∧
      (movingCover S hx).Separate f A t ∧
      T.value u.target p hx =ᶠ[𝓝 p] (Display.full f A t).potential

theorem local_of_framed (h : framedDisks hr T) :
    localTest hr T (sourceConnections hr) := by
  intro j x u hp hs
  let p := complexify (WP.dimension g n) x
  obtain ⟨hx,S,A,f,t,hA,hsep,he⟩ := h j x hp hs
  let Y := local_symbol (f := T.value u.target p hx) f A t hsep he
  refine ⟨p,hx,W.contains u.target p hx,Y,S,Equiv.refl _,?_⟩
  exact Mixed.framed_compatible S Y (Equiv.refl _) hx hA
    (fun r z => (moving_weight S hx r z).symm) (fun _ _ => rfl)

def framedTests : Prop :=
  0 < WP.dimension g n →
    ∃ (V : Windows (frames hr)) (A : Localized V), framedDisks hr A

theorem framed_columns (h : framedTests hr) : positiveColumn hr := by
  intro hd
  obtain ⟨V,A,hA⟩ := h hd
  exact ⟨V,A,sourceConnections hr,
    column_of_local hr _ _ (local_of_framed hr A hA)⟩

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
