import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCollisionCoordinate
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetArcRank

/-! Existence of an actual fibre disk of Chern mass one at every retained marking. -/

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


open Collision.Weight Metric Set


local notation "q" => complexify (WP.dimension g (n + 1))
local notation "H" => Clutch.Contract.stableSystem hr


local notation "e₀" => WP.dimension g (n + 1)
local notation "base" => Spec (CommRingCat.of ℂ)


set_option maxHeartbeats 1600000 in
-- Compare the fixed algebraic lift with the chart on the real source atlas.
theorem collision_mass (C : StableMarkedCurveFamily base g n)
    [Smooth C.prestable.projection] (t : Fin n) :
    ∃ (i : Index (families hr₁)) (z : Model e₀),
      z ∈ ((source hr) i).coordinates.domain ∧
      Nonempty ((domains hr).curve ((forget hr).onIndex i) ((forget hr).onChart i z) ⟶ C) ∧
      Projection.collides H (source hr) i t z ∧
      ∃ (p : ℂ → Model e₀) (r : ℝ), 0 < r ∧ ContDiff ℝ ∞ p ∧ p 0 = z ∧
      (∀ w, p w ∈ ((source hr) i).coordinates.domain) ∧
      (∀ w ∈ closedBall (0 : ℂ) r, (forget hr).onChart i (p w) = (forget hr).onChart i z ∧
        (forget hr).density i t (p w) = w ∧ AnalyticAt ℂ p w) ∧
      (∀ᶠ y in 𝓝 z, (forget hr).onChart i y = (forget hr).onChart i z →
        p ((forget hr).density i t y) = y) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        IntegrableOn (readDisk (localized hr t ε) i ((complexify e₀).symm ∘ p)) (ball 0 r) ∧
        (∫ w in ball 0 r, readDisk (localized hr t ε) i ((complexify e₀).symm ∘ p) w) = 1 := by
  obtain ⟨i,z,hz,⟨u⟩,hc⟩ := (forget hr).centre hr (atlas hr₁) t C
  have hs := Forget.Fibre.Arc.collision_rank hr (forget hr) (atlas hr₁) R₀ i hz t hc
  exact ⟨i,z,hz,⟨u⟩,hc,intersection_at hr t i hz u hc hs⟩

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
