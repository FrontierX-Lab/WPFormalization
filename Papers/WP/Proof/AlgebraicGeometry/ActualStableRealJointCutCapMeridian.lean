import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutRegularCircle

/-! The actual circle period of a cutoff, read in the stabilization coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open _root_.AlgebraicGeometry CategoryTheory Filter
open scoped _root_.Topology ContDiff
open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "I₀" => Index (families (stable_succ hr))
local notation "R" => complexify d₀
local notation "V" => RealModel d₀


open scoped Real

theorem cap_meridian (t : Fin n) (j : I₀) {x : V} (hx : x ∈ (Y₀).chart j)
    (hz : (sectionAt hr t).coord j x = 0)
    (hs : Smooth ((domains hr).curve ((forget hr).onIndex j)
      ((forget hr).onChart j ((R) x))).prestable.projection) :
    ∃ q : ℂ → V, q 0 = x ∧ ContDiff ℝ ∞ q ∧ AnalyticAt ℂ ((R) ∘ q) 0 ∧
      (∀ w, q w ∈ (Y₀).chart j) ∧
      (forget hr).onChart j ∘ ((R) ∘ q) =ᶠ[𝓝 0]
        (fun _ => (forget hr).onChart j ((R) x)) ∧
      (sectionAt hr t).coord j ∘ q =ᶠ[𝓝 0] id ∧
      ∀ (ε a : ℝ) (η : (Y₀).forms 1),
        Tendsto (fun r => ∫ u in (0 : ℝ)..2 * π,
          (a • collisionAngular hr t ε j + η.val j) ((q ∘ circleMap 0 r) u)
            ![deriv (q ∘ circleMap 0 r) u]) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  obtain ⟨q, h₀, hq, ha, hi, hb, ht, _⟩ := collision_meridian hr t j hx hz hs
  refine ⟨q, h₀, hq, ha, hi, hb, ht, fun ε a η => ?_⟩
  let α := fun (r u : ℝ) => collisionAngular hr t ε j ((q ∘ circleMap 0 r) u)
    ![deriv (q ∘ circleMap 0 r) u]
  have hm : Tendsto (fun r => ∫ u in (0 : ℝ)..2 * π, α r u)
      (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    (W₀ t).angle_period (sectionAt hr t) (localized hr t ε) hq (hi 0) ht
  have hp := hm.eventually (eventually_ne_nhds one_ne_zero)
  obtain ⟨hη, he⟩ := regular_circle hr hq (hi 0) η
  have hlim := (hm.const_mul a).add hη
  rw [mul_one, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hp, he] with r hn hir
  have hiα : IntervalIntegrable (α r) volume 0 (2 * π) :=
    by_contradiction fun h => hn (intervalIntegral.integral_undef h)
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hiα.const_mul a) hir]
  rfl

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
