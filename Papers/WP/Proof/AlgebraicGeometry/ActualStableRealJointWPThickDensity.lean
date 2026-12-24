import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreDensity
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFlatDisk

/-! On the complementary part of every genuine disk only hyperbolic entropy remains. -/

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


open Relative Extension

theorem vertical_support (hx : x ∈ smoothOpen hr i) (S : Sys) (k : Fin S.size)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (S.disk k).r)
    (hn : let _ := hx.2
      S.verticalReading R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ k z ≠ 0) :
    (source hr).orbit ⟨(S.patch k).i, (S.patch k).a z, (S.patch k).lands z⟩ ∈
      activeCurvature hr μ := by
  let _ := hx.2
  refine subset_closure ⟨_,_,(S.patch k).lands z,rfl,fun hf => hn ?_⟩
  obtain ⟨A,ha⟩ := S.nearby_curvature R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ
  obtain ⟨u,hu,hv,heq⟩ := Framed.vertical S R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ ha
  have ht := flat_vertical S R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ hz hf
    (heq k z (Metric.ball_subset_closedBall hz))
  have hm : ContDiff ℝ ∞ (restrict (c₀ x) (u k)) :=
    (hu k).comp (contDiff_const.prodMk contDiff_id)
  have hh : A.vertical (c₀ x) k z =
      S.verticalReading R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ k z :=
    ha.reading S R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ k z (Metric.ball_subset_closedBall hz) _ _
  rw [←hh,hv,Plane.harmonic hm ht.harmonic]

theorem raw_off_active (hx : x ∈ smoothOpen hr i) (S : Sys) (k : Fin S.size) (z : ℂ)
    (hz : (source hr).orbit ⟨(S.patch k).i, (S.patch k).a z, (S.patch k).lands z⟩ ∉
      activeCurvature hr μ) :
    let _ := hx.2
    rawDensity μ U hx S k z =
      S.weight k k z * (fibreRatio μ (S.patch k) U z *
        (Real.exp (hyperbolicLog hr U (S.disk k) z) / π)) := by
  intro hsm
  rw [rawDensity]
  by_cases he : S.weight k k z = 0
  · rw [he,zero_mul,zero_mul]
  have hm := Metric.ball_subset_ball (S.disk k).small_lt.le
    (S.weight_inner k (subset_closure (show z ∈ Function.support (S.weight k k) from he)))
  have hv := not_not.mp (mt (vertical_support μ hx S k hm) hz)
  rw [hv,zero_add]
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
