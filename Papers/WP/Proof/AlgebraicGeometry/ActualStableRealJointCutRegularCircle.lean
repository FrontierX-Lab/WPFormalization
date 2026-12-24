import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutMeridian
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPeriod

/-! The actual circle period of a cutoff, including arbitrary globally smooth corrections. -/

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

theorem regular_circle {q : ℂ → V} {j : I₀} (hq : ContDiff ℝ ∞ q)
    (hx : q 0 ∈ (Y₀).chart j) (η : (Y₀).forms 1) :
    Tendsto (fun r => ∫ t in (0 : ℝ)..2 * π,
      η.val j ((q ∘ circleMap 0 r) t) ![deriv (q ∘ circleMap 0 r) t])
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), IntervalIntegrable
        (fun t => η.val j ((q ∘ circleMap 0 r) t) ![deriv (q ∘ circleMap 0 r) t])
        volume 0 (2 * π) := by
  let v := fun z => fderiv ℝ q z (Complex.I * z)
  let f := fun z => η.val j (q z) ![v z]
  have hc : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt f z := by
    have hi := hq.continuous.continuousAt.tendsto.eventually
      (((Y₀).chartOpen j).eventually_mem hx)
    filter_upwards [hi] with z hz
    have h₁ := ((η.property.1 j).contDiffAt (((Y₀).chartOpen j).mem_nhds hz)).continuousAt.comp
      (hq.continuous.continuousAt (x := z))
    have h₂ : ContinuousAt v z :=
      (hq.continuous_fderiv (by simp)).continuousAt.clm_apply
        (continuousAt_const.mul continuousAt_id)
    let P := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
      (E := V) (F := ℝ) (0 : Fin 1)
    apply ((P.symm.continuous.continuousAt.comp h₁).clm_apply h₂).congr
    exact Eventually.of_forall fun y => congrArg (fun m => m ![v y]) (P.apply_symm_apply _)
  have he (r : ℝ) : (fun t => η.val j ((q ∘ circleMap 0 r) t)
      ![deriv (q ∘ circleMap 0 r) t]) = f ∘ circleMap 0 r := by
    funext t
    have hd := ((hq.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_circleMap 0 r t)).deriv
    rw [hd, mul_comm _ Complex.I]
    rfl
  simp_rw [he]
  constructor
  · have hm := Collision.Weight.shrinking_circles (eventually_nhdsWithin_of_eventually_nhds hc)
      (hc.self_of_nhds.tendsto.mono_left nhdsWithin_le_nhds)
    have h₀ : f 0 = 0 := by
      have hz : v 0 = 0 := by simp [v]
      change η.val j (q 0) ![v 0] = _
      rw [hz]
      exact ContinuousAlternatingMap.map_coord_zero _ 0 rfl
    rw [h₀, mul_zero] at hm
    exact hm
  obtain ⟨ρ, hρ, h'⟩ := Metric.mem_nhds_iff.mp hc
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hρ)] with r hr hlt
  apply Continuous.intervalIntegrable
  apply continuous_iff_continuousAt.mpr
  intro t
  have ht : circleMap 0 r t ∈ Metric.ball (0 : ℂ) ρ := by
    rwa [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr]
  exact (h' ht).comp (continuous_circleMap _ _).continuousAt

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
