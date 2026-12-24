import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTransverse
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetCollisionDisk

/-! A local intersection on the actual smooth fibre using stabilization as the disk coordinate. -/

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
-- Identify the real localized curvature with the analytic chart on the fixed atlas.
theorem intersection_at (t : Fin n) (i : Index (families hr₁)) {z : Model e₀}
    (hz : z ∈ ((source hr) i).coordinates.domain)
    {C : StableMarkedCurveFamily base g n} [Smooth C.prestable.projection]
    (u : (domains hr).curve ((forget hr).onIndex i) ((forget hr).onChart i z) ⟶ C)
    (hc : Projection.collides H (source hr) i t z)
    (hs : Function.Surjective (fderiv ℂ ((forget hr).onChart i) z)) :
    ∃ (p : ℂ → Model e₀) (r : ℝ), 0 < r ∧ ContDiff ℝ ∞ p ∧ p 0 = z ∧
      (∀ w, p w ∈ ((source hr) i).coordinates.domain) ∧
      (∀ w ∈ closedBall (0 : ℂ) r, (forget hr).onChart i (p w) = (forget hr).onChart i z ∧
        (forget hr).density i t (p w) = w ∧ AnalyticAt ℂ p w) ∧
      (∀ᶠ y in 𝓝 z, (forget hr).onChart i y = (forget hr).onChart i z →
        p ((forget hr).density i t y) = y) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        IntegrableOn (readDisk (localized hr t ε) i ((complexify e₀).symm ∘ p)) (ball 0 r) ∧
        (∫ w in ball 0 r, readDisk (localized hr t ε) i ((complexify e₀).symm ∘ p) w) = 1 := by
  obtain ⟨p,hp,ha,hx,hm,hf,hd,he⟩ :=
    (forget hr).collision_disk hr D₀ (atlas hr) (atlas hr₁) i hz t u hc hs
  have hne : deriv ((forget hr).density i t ∘ p) 0 ≠ 0 := by rw [hd.deriv_eq]; simp
  let U := {w | (forget hr).onChart i (p w) = (forget hr).onChart i z ∧
    (forget hr).density i t (p w) = w ∧ AnalyticAt ℂ p w}
  have hU : U ∈ 𝓝 (0 : ℂ) := hf.and (hd.and ha.eventually_analyticAt)
  obtain ⟨r,hr',hu,_,hl⟩ := local_intersection hr t i p ha (hm 0)
    (by rwa [hx]) hne hU
  exact ⟨p,r,hr',hp,hx,hm,fun _ hw => hu hw,he,hl⟩
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
