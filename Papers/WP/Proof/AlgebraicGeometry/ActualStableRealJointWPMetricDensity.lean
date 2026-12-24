import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMetricOffMarks

/-! The actual vertical density stabilizes off the centre of each supporting disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

variable {hr} (μ : SourceMetric hr) (N : InteriorSource hr)
    {W : NormalWindows (frames hr)} (hW : AdaptedWindows W)
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density

open Forget.Fibre Physical.Liouville

def interiorDensity (hx : x ∈ smoothOpen hr i) (S : Sys) (k : Fin S.size) (z : ℂ) : ℝ :=
  let _ := hx.2
  let f := (S.patch k).sheet R₀ hx.1 D₀ (atlas hr) (atlas hr₁)
  let b := (S.patch k).i
  let p := (c₀ x, z)
  let u := fun w => Real.log (N.normSq b w)
  (variationPartition hx S).wt k z *
    ((u (f p) - logMetric μ b (f p)) *
    (S.verticalReading R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ k z +
      hessian (Hermitian.J d₁) u (fderiv ℝ f p (ver (Model d₀) 1))
        (fderiv ℝ f p (ver (Model d₀) Complex.I)) (f p)))

theorem variation_stable (hx : x ∈ smoothOpen hr i) (S : Sys) (k : Fin S.size) {z : ℂ}
    (hne : z ≠ 0) :
    ∀ᶠ j in atTop, variation μ (approximation N j) hx S k z = interiorDensity μ N hx S k z := by
  let _ := hx.2
  by_cases hh : (variationPartition hx S).wt k z = 0
  · filter_upwards with j
    change (variationPartition hx S).wt k z * _ = (variationPartition hx S).wt k z * _
    rw [hh, zero_mul, zero_mul]
  let C := S.familyCover R₀ hx.1 D₀ (atlas hr) (atlas hr₁)
  have hz : z ∈ Metric.closedBall (0 : ℂ) (S.disk k).r :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (S.disk k).small_lt.le
      ((S.motion R₀ hx.1 D₀ (atlas hr) (atlas hr₁)).inner k (subset_closure
        (show (c₀ x, z) ∈ Function.support (C.weight k k) from hh))))
  let f := (S.patch k).sheet R₀ hx.1 D₀ (atlas hr) (atlas hr₁)
  let b := (S.patch k).i
  let p := (c₀ x, z)
  let u := fun w => Real.log (N.normSq b w)
  filter_upwards [approximation_agrees N b (sheet_valid hx S k hz hne)] with j hj
  have hu : logMetric (approximation N j) b =ᶠ[𝓝 (f p)] u := by
    filter_upwards [hj] with v hv
    exact congrArg Real.log hv
  exact congrArg ((variationPartition hx S).wt k z * ·)
    (congrArg₂ (· * ·) (congrArg (· - logMetric μ b (f p)) hu.self_of_nhds)
      (congrArg (S.verticalReading R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ k z + ·)
        (Relative.congr (Hermitian.J d₁) hu _ _)))

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
