import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreMass

/-! Every actual hyperbolic relative density is absolutely integrable, even at a marking. -/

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

theorem raw_integrable (hx : x ∈ smoothOpen hr i) (S : Sys) (k : Fin S.size) :
    Integrable (rawDensity μ U hx S k) := by
  let _ := hx.2
  let D := S.patch k
  let K := tsupport (S.weight k k)
  have hk : IsCompact K := S.weight_compact k
  have hi {z} (hz : z ∈ K) : z ∈ Metric.ball (0 : ℂ) D.disk.r :=
    Metric.ball_subset_ball D.disk.small_lt.le (S.weight_inner k hz)
  obtain ⟨A, ha⟩ := S.nearby_curvature R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ
  let a := S.verticalReading R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ k
  have hc {z} (hz : z ∈ Metric.ball (0 : ℂ) D.disk.r) : ContinuousAt a z := by
    apply (A.continuous (c₀ x) k).continuousAt.congr
    filter_upwards [Metric.isOpen_ball.eventually_mem hz] with w hw
    exact ha.reading S R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ k w
      (Metric.ball_subset_closedBall hw) _ _
  have hs {z} (hz : z ∈ K) (ho : ∀ j, D.disk.point z ≠ (Y).prestable.marks j) :
      ContinuousAt (rawDensity μ U hx S k) z := by
    have hj := (ratio_smooth μ D U (hi hz) ho).continuousAt
    have hg := (hyperbolic_smooth D U (hi hz) ho).continuousAt
    exact (S.weight_smooth k k).continuous.continuousAt.mul (hj.mul
      ((hc (hi hz)).add (hg.rexp.div_const π)))
  refine (integrableOn_iff_integrable_of_support_subset (s := K)
    (fun z hz => subset_closure (show z ∈ Function.support (S.weight k k)
      from left_ne_zero_of_mul hz))).mp ?_
  by_cases hm : ∃ j, D.disk.point 0 = (Y).prestable.marks j
  · obtain ⟨j, hj⟩ := hm
    have h₀ : (0 : ℂ) ∈ Metric.ball (0 : ℂ) D.disk.r := Metric.mem_ball_self D.disk.pos
    obtain ⟨_, hl⟩ := ratio_cusp μ D U j hj
    have ht := scaled_vertical (hyperbolic_cusp hr U D.disk h₀ j hj)
      (hc h₀) (S.weight_smooth k k).continuous.continuousAt
    obtain ⟨ε, hε, h⟩ := local_mass (raw_measurable μ U hx S k) (fun z => by
      rw [rawDensity]
      change S.weight k k z * (fibreRatio μ D U z * (a z +
        Real.exp (hyperbolicLog hr U D.disk z) / π)) = _
      ring) hl ht
    have hj' : ContinuousOn (rawDensity μ U hx S k) (K \ Metric.ball (0 : ℂ) ε) := by
      intro z hz
      apply (hs hz.1 ?_).continuousWithinAt
      intro l he
      have he' := D.isolated z (Metric.ball_subset_closedBall (hi hz.1)) l he
      exact hz.2 (he'.symm ▸ Metric.mem_ball_self hε)
    have hm' := hj'.integrableOn_compact (μ := volume) (hk.diff Metric.isOpen_ball)
    exact (h.union hm').mono_set (by exact fun z hz => or_iff_not_imp_left.mpr fun h => ⟨hz,h⟩)
  apply ContinuousOn.integrableOn_compact hk
  intro z hz
  apply (hs hz ?_).continuousWithinAt
  intro l he
  have he' := D.isolated z (Metric.ball_subset_closedBall (hi hz)) l he
  exact hm ⟨l, by rw [← he']; exact he⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
