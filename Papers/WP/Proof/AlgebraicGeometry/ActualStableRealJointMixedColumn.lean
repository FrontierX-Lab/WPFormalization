import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedWindow
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreMixedVector

/-! A scalar test on smooth fibres without any factor from the base cover. -/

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

def columnTest : Prop :=
  let β := (realDiagram S₀).wedge (b 0).curvature (b 0).curvature
  ∀ j x, let u := (baseCover hr).normalized R₀ j
    0 < u.realWeight x → Smooth (targetCurve hr j x).prestable.projection →
    (∀ a p q, Integrable (coefficient (regular hr) D₀ U₀ V₀ β j x a p q) parameterMeasure) ∧
    (let I := u.target
     ∃ y, ∃ hy, (changeMap R₀).onChart I x ∈ (W.patch ((changeMap R₀).onIndex I) y hy).domain ∧
     ∃ H : Symbol (T.value ((changeMap R₀).onIndex I) y hy) ((changeMap R₀).onChart I x),
     ∀ i l, columnSum (regular hr) D₀ U₀ V₀ β j x i l =
       H.integral (along R₀ I x i) (along R₀ I x l))


theorem from_column (ht : columnTest hr T b) : GermForgetful g n := by
  apply from_window hr T b
  intro j x u hp hs
  obtain ⟨ha,y,hy,hq,H,h⟩ := ht j x hp hs
  refine ⟨raw_integral (regular hr) D₀ U₀ V₀ _ j x ha,y,hy,hq,H,fun i l => ?_⟩
  rw [column_entries (regular hr) D₀ U₀ V₀,h i l]

include hr in
theorem zero_dimension (hd : WP.dimension g n = 0) : GermForgetful g n := by
  apply from_square hr
  intro i hi
  omega

def positiveColumn : Prop :=
  0 < WP.dimension g n →
    ∃ (A : Windows (frames hr)) (t : Localized A) (c : Connections (arrows hr)),
      columnTest hr t c

theorem from_positive (hh : positiveColumn hr) : GermForgetful g n := by
  rcases Nat.eq_zero_or_pos (WP.dimension g n) with hd|hd
  · exact zero_dimension hr hd
  obtain ⟨_,t,c,h⟩ := hh hd
  exact from_column hr t c h

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
