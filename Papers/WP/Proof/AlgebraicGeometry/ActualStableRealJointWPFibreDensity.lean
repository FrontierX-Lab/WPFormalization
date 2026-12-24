import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreRatioSmooth

/-! The raw hyperbolic variation density is measurable on every actual fibre disk. -/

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

open Surface
variable (U : UniformizesCurves hr)

def rawDensity (hx : x ∈ smoothOpen hr i) (S : Sys) (k : Fin S.size) (z : ℂ) : ℝ :=
  let _ := hx.2
  S.weight k k z * (fibreRatio μ (S.patch k) U z *
    (S.verticalReading R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ k z +
      Real.exp (hyperbolicLog hr U (S.disk k) z) / π))

theorem raw_measurable (hx : x ∈ smoothOpen hr i) (S : Sys) (k : Fin S.size) :
    Measurable (rawDensity μ U hx S k) := by
  let _ := hx.2
  apply measurable_of_continuousOn_compl_singleton (0 : ℂ)
  intro z hz
  apply ContinuousAt.continuousWithinAt
  by_cases hs : z ∈ tsupport (S.weight k k)
  · have hm : z ∈ Metric.ball (0 : ℂ) (S.disk k).r :=
      Metric.ball_subset_ball (S.disk k).small_lt.le (S.weight_inner k hs)
    have ho : ∀ j, (S.disk k).point z ≠ (Y).prestable.marks j :=
      fun j h => hz ((S.patch k).isolated _ (Metric.ball_subset_closedBall hm) j h)
    have hj := (ratio_smooth μ (S.patch k) U hm ho).continuousAt
    have hg := (hyperbolic_smooth (S.patch k) U hm ho).continuousAt
    obtain ⟨A, ha⟩ := S.nearby_curvature R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ
    have hr' : ContinuousAt (S.verticalReading R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ k) z := by
      apply (A.continuous (c₀ x) k).continuousAt.congr
      filter_upwards [Metric.isOpen_ball.eventually_mem hm] with w hw
      exact ha.reading S R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ k w
        (Metric.ball_subset_closedBall hw) _ _
    exact (S.weight_smooth k k).continuous.continuousAt.mul (hj.mul
      (hr'.add (hg.rexp.div_const π)))
  apply (continuousAt_const (y := (0 : ℝ))).congr
  filter_upwards [(isClosed_tsupport _).isOpen_compl.eventually_mem hs] with w hw
  have hw' : S.weight k k w = 0 := image_eq_zero_of_notMem_tsupport hw
  rw [rawDensity, hw', zero_mul]

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
