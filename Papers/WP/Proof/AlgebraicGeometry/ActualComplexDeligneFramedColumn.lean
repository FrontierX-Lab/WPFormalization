import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFramedCompatibility

/-! Recover the actual forgetful column from energy germs with any framed extension. -/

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

def framedEnergy : Prop :=
  ∀ j x, let u := (baseCover hr).normalized R₀ j
    0 < u.realWeight x →
    ∀ _hs : Smooth (targetCurve hr j x).prestable.projection,
    let p := complexify (WP.dimension g n) x
    ∃ (hx : p ∈ (domains hr u.target).coordinates.domain)
      (S : Forget.Fibre.System (forget hr) (targetCurve hr j x))
      (K : Curvature (movingCover S hx))
      (f t : Relative.Field (movingCover S hx)),
      S.Framed R₀ hx D₀ (atlas hr) (atlas hr₁) (freshMetric hr) K ∧
      (movingCover S hx).Separate f K t ∧
      T.value u.target p hx =ᶠ[𝓝 p] (Display.full f K t).potential

set_option maxHeartbeats 1800000 in
-- Identify the two alternating forms via their values on pairs of vectors.
theorem local_of_framed (h : framedEnergy hr T) :
    localTest hr T (sourceConnections hr) := by
  intro j x u hp hs
  let p := complexify (WP.dimension g n) x
  obtain ⟨hx,S,K,f,t,hK,hsep,he⟩ := h j x hp hs
  let Y := local_symbol (f := T.value u.target p hx) f K t hsep he
  refine ⟨p,hx,W.contains u.target p hx,Y,S,Equiv.refl _,?_⟩
  apply Mixed.framed_compatible S Y (Equiv.refl _) hx
    (fun r z => (moving_weight S hx r z).symm)
  intro r z hz
  change (freshCurvature S hx).form r (p, z) = K.form r (p, z)
  ext a
  have ha : a = ![a 0, a 1] := by funext i; fin_cases i <;> rfl
  rw [ha]
  have hb := Metric.ball_subset_closedBall hz
  exact (fresh_eq S hx r hb (a 0) (a 1)).trans
    (Forget.Fibre.System.Framed.reading S R₀ hx D₀ (atlas hr) (atlas hr₁)
      (freshMetric hr) hK r z hb (a 0) (a 1)).symm

theorem framed_column (h : 0 < WP.dimension g n →
    ∃ (W : Windows (frames hr)) (A : Localized W), framedEnergy hr A) :
    positiveColumn hr := by
  intro hd
  obtain ⟨W,A,hA⟩ := h hd
  exact ⟨W,A,sourceConnections hr,column_of_local hr _ _ (local_of_framed hr A hA)⟩
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
