import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreRatio

/-! Recenter a lift to obtain smoothness at every ordinary point of the entire disk. -/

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

theorem ratio_smooth (hz : z ∈ Metric.ball (0 : ℂ) D.disk.r)
    (ho : ∀ j, D.disk.point z ≠ C.prestable.marks j) :
    ContDiffAt ℝ ∞ (fibreRatio μ D U) z := by
  obtain ⟨E, hE⟩ := Patch.exists_at hr (forget hr) C D₀ (atlas hr) (atlas hr₁)
    ⟨D.disk.point z, D.disk.ground_eq (Metric.ball_subset_closedBall hz)⟩
  have he : E.disk.point 0 = D.disk.point z := hE
  have h₀ : (0 : ℂ) ∈ Metric.ball 0 E.disk.r := Metric.mem_ball_self E.disk.pos
  have hf : ∀ j, E.disk.point 0 ≠ C.prestable.marks j := by rw [he]; exact ho
  have hc := square_centre E U hf
  have hn := square_positive hr U _ (patch_valid E h₀ hf)
  have hl : ContDiffAt ℝ ∞ (fibreRatio μ E U) 0 :=
    (hc.log hn.ne').sub ((log_smooth μ (E.lands 0)).comp 0
      ((E.analytic 0 (Metric.ball_subset_closedBall h₀)).contDiffAt.restrict_scalars ℝ))
  have hx : z ∈ D.disk.overlap E.disk := ⟨hz, 0, h₀, he.symm⟩
  have ht := D.disk.transfer_eq E.disk hz h₀ he.symm
  rw [← ht] at hl
  apply (hl.comp z ((D.disk.transfer_analytic E.disk hx).contDiffAt.restrict_scalars ℝ)
    ).congr_of_eventuallyEq
  filter_upwards [(D.disk.overlap_open E.disk).eventually_mem hx] with w hw
  obtain ⟨hu, hv⟩ := D.disk.moves E.disk hw
  apply ratio_equal μ D U E hw.1 hu hv
  intro j h
  have hj := E.isolated _ (Metric.ball_subset_closedBall hu) j (hv.symm.trans h)
  exact hf j (by rw [← hj]; exact hv.symm.trans h)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
