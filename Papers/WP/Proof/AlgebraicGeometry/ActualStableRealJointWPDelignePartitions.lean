import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneAnomaly
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCollarFamily

/-! Every weighted variation is continuous on the entire disk after extension by zero. -/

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


variable {hr} (μ ν : SourceMetric hr)
    {W W' : NormalWindows (frames hr)} (hW : AdaptedWindows W) (hW' : AdaptedWindows W')
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density Physical.Liouville

def variationPartition (hx : x ∈ smoothOpen hr i) (S : Sys) : Partition (Fin S.size) :=
  let _ := hx.2
  let C := fibre (S.familyCover R₀ hx.1 D₀ (atlas hr) (atlas hr₁))
  ⟨fun k => C.weight k k, fun k => (C.smooth k k).continuous, C.compact⟩

def unweightedVariation (hx : x ∈ smoothOpen hr i) (S : Sys) (k : Fin S.size) (z : ℂ) : ℝ :=
  let _ := hx.2
  S.logRatio R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ ν k z *
    (S.verticalReading R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ k z +
      S.verticalReading R₀ hx.1 D₀ (atlas hr) (atlas hr₁) ν k z)

theorem variation_continuous (hx : x ∈ smoothOpen hr i) (S : Sys) (k : Fin S.size) :
    Continuous (variation μ ν hx S k) := by
  let _ := hx.2
  obtain ⟨A, ha⟩ := S.nearby_curvature R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ
  obtain ⟨B, hb⟩ := S.nearby_curvature R₀ hx.1 D₀ (atlas hr) (atlas hr₁) ν
  obtain ⟨u, hu, _⟩ := S.ratio_field R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ ν ha hb
  let C := S.familyCover R₀ hx.1 D₀ (atlas hr) (atlas hr₁)
  have h : variation μ ν hx S k = fun z => (variationPartition hx S).wt k z *
      (u.val k z * (A.vertical (c₀ x) k z + B.vertical (c₀ x) k z)) := by
    funext z
    change C.weight k k (c₀ x, z) * _ = C.weight k k (c₀ x, z) * _
    by_cases hh : C.weight k k (c₀ x, z) = 0
    · rw [hh, zero_mul, zero_mul]
    have hz : z ∈ Metric.closedBall (0 : ℂ) (S.disk k).r :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (S.disk k).small_lt.le
        ((S.motion R₀ hx.1 D₀ (atlas hr) (atlas hr₁)).inner k (subset_closure
          (show (c₀ x, z) ∈ Function.support (C.weight k k) from hh))))
    have hm := ha.reading S R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ k z hz
    have hn := hb.reading S R₀ hx.1 D₀ (atlas hr) (atlas hr₁) ν k z hz
    rw [hu _ _ hz]
    exact congrArg (_ * ·) (congrArg (_ * ·) (congrArg₂ (· + ·) (hm _ _).symm (hn _ _).symm))
  rw [h]
  exact ((variationPartition hx S).continuous k).mul ((u.smooth k).continuous.mul
    ((A.continuous _ k).add (B.continuous _ k)))

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
