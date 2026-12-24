import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreLogarithmicArea

/-! Actual vertical curvature from the squared norm on the ordinary locus. -/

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
variable {C : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n}
    [Smooth C.prestable.projection] (D : Patch (forget hr) C)
    (U : UniformizesCurves hr) {z : ℂ}
local notation "A" => Deligne.Adjunction.atlas C
local notation "W'" q:max => ActualRelativeCanonicalModuleFrame.originalOpen ((A) q)
local notation "Q₁" => domains hr₁
local notation "sq" => hyperbolicSquare hr U D.i ∘ D.a

theorem native_reading (hN : ∀ i z, z ∈ valid hr₁ i → N.normSq i z = hyperbolicSquare hr U i z)
    (hz : z ∈ Metric.ball (0 : ℂ) D.disk.r) (ho : ∀ j, D.disk.point z ≠ C.prestable.marks j) :
    hessian (Hermitian.J d₁) (fun y => Real.log (N.normSq D.i y))
      (fderiv ℝ D.a z 1) (fderiv ℝ D.a z Complex.I) (D.a z) =
        Real.exp (hyperbolicLog hr U D.disk z) / π := by
  obtain ⟨c, hc, hn, he⟩ := ordinary_frame D U hz ho
  obtain ⟨b, hb⟩ := hyperbolic_regular hr U D.disk hz ho
  have hm : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball 0 D.disk.r ∧
      ∀ j, D.disk.point w ≠ C.prestable.marks j := by
    by_cases hz' : z = 0
    · subst z
      filter_upwards [Metric.isOpen_ball.eventually_mem hz] with w hw
      exact ⟨hw, fun j h => ho j (by rwa [← D.isolated _ (Metric.ball_subset_closedBall hw) j h])⟩
    filter_upwards [Metric.isOpen_ball.eventually_mem hz,
      isOpen_compl_singleton.eventually_mem (show z ∈ ({0} : Set ℂ)ᶜ from hz')] with w hw hw'
    exact ⟨hw, fun j h => hw' (D.isolated _ (Metric.ball_subset_closedBall hw) j h)⟩
  have hv := patch_valid D hz ho
  have hf : ∀ᶠ w in 𝓝 (D.a z), ContDiffAt ℝ ∞ (fun y => Real.log (N.normSq D.i y)) w := by
    filter_upwards [(valid_open hr₁ D.i).eventually_mem hv] with w hw
    exact ((N.smooth D.i).contDiffAt ((valid_open hr₁ D.i).mem_nhds hw)).log
      (N.positive D.i w hw).ne'
  apply read_vertical (D.analytic z (Metric.ball_subset_closedBall hz)) hf
    (hm.mono fun _ h => hyperbolic_smooth D U h.1 h.2)
    (hb.mono fun _ h => ⟨h.1, h.2.2.1⟩) hc hn
  filter_upwards [hm, he] with w hw he'
  exact congrArg Real.log ((hN _ _ (patch_valid D hw.1 hw.2)).trans he')

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
