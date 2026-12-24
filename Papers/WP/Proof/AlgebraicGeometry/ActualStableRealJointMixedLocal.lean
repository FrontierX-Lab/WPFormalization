import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedCompatibility

/-! A pointwise fibre condition for the geometric logarithmic pushforward. -/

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


def localTest : Prop :=
  let β := (realDiagram S₀).wedge (b 0).curvature (b 0).curvature
  ∀ j x, let u := (baseCover hr).normalized R₀ j
    0 < u.realWeight x →
    ∀ _hs : Smooth (targetCurve hr j x).prestable.projection,
    let I := u.target
    ∃ y, ∃ hy, (changeMap R₀).onChart I x ∈ (W.patch ((changeMap R₀).onIndex I) y hy).domain ∧
    ∃ H : Symbol (T.value ((changeMap R₀).onIndex I) y hy) ((changeMap R₀).onChart I x),
    ∃ (S : Forget.Fibre.System (forget hr) (targetCurve hr j x)) (e : Fin S.size ≃ H.Index),
    ∀ i l, Mixed.compatible S β i l H (along R₀ I x i) (along R₀ I x l) e

theorem column_of_local (ht : localTest hr T b) : columnTest hr T b := by
  intro j x u hp hs
  obtain ⟨y,hy,hq,H,S,e,he⟩ := ht j x hp hs
  constructor
  · exact fun r i l => (Mixed.from_entry S _ i l H _ _ (he i l)).integrable r hp.ne'
  exact ⟨y,hy,hq,H,fun i l => Mixed.column_integral S _ i l H _ _ (he i l) hp.ne'⟩

theorem from_local (ht : localTest hr T b) : GermForgetful g n :=
  from_column hr T b (column_of_local hr T b ht)

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
