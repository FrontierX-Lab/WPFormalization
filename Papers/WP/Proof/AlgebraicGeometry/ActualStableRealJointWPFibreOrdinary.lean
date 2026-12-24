import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreAreaArrow

/-! A local holomorphic factor at every ordinary point, without a family of developing maps. -/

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

theorem ordinary_frame (hz : z ∈ Metric.ball (0 : ℂ) D.disk.r)
    (ho : ∀ j, D.disk.point z ≠ C.prestable.marks j) :
    areaFrame D U z := by
  obtain ⟨E, hE⟩ := Patch.exists_at hr (forget hr) C D₀ (atlas hr) (atlas hr₁)
    ⟨D.disk.point z, D.disk.ground_eq (Metric.ball_subset_closedBall hz)⟩
  have he : E.disk.point 0 = D.disk.point z := hE
  have h₀ : (0 : ℂ) ∈ Metric.ball 0 E.disk.r := Metric.mem_ball_self E.disk.pos
  have hf : ∀ j, E.disk.point 0 ≠ C.prestable.marks j := by rw [he]; exact ho
  let B := E.disk.along (𝟙 C)
  have hb (w) : B.point w = E.disk.point w :=
    (Disk.along_point (𝟙 C) E.disk w).trans (Category.comp_id _)
  have hc : D.disk.point z = B.point 0 := (hb 0 |>.trans he).symm
  have hx : z ∈ D.disk.overlap B := ⟨hz, 0, h₀, hc⟩
  let t := D.disk.transfer B
  have ht : t z = 0 := D.disk.transfer_eq B hz h₀ hc
  have hd := D.disk.transfer_analytic B hx
  have hm : ∀ᶠ w in 𝓝 z, D.disk.point w = E.disk.point (t w) :=
    ((D.disk.overlap_open B).eventually_mem hx).mono fun w hw =>
      (D.disk.moves B hw).2.trans (hb _)
  obtain ⟨a, ha, hna, ea⟩ := square_arrow D U E t hd hz ht hf hm
  obtain ⟨c, hh, hn, eh⟩ := centre_frame E U hf
  have hu : AnalyticAt ℂ c (t z) := ht.symm ▸ hh
  have hu' : c (t z) ≠ 0 := ht.symm ▸ hn
  let b := fun w => a w * c (t w) * deriv t w
  have hnt : deriv t z ≠ 0 := disk_deriv D.disk B hx
  refine ⟨b, (ha.mul (hu.comp hd)).mul hd.deriv, mul_ne_zero (mul_ne_zero hna hu') hnt, ?_⟩
  have hi : Tendsto t (𝓝 z) (𝓝 0) := by
    rw [← ht]
    exact hd.continuousAt.tendsto
  filter_upwards [(D.disk.overlap_open B).eventually_mem hx, ea, hi.eventually eh]
    with w hw hw' hw''
  have hg := D.disk.moves B hw
  have hq : ∀ i, E.disk.point (t w) ≠ C.prestable.marks i := by
    intro i h
    have hs := E.isolated _ (Metric.ball_subset_closedBall hg.1) i h
    exact hf i (by rw [← hs]; exact h)
  have hl : Real.exp (hyperbolicLog hr U D.disk w) =
      Real.exp (hyperbolicLog hr U E.disk (t w)) * Complex.normSq (deriv t w) :=
    hyperbolic_change hr U U D.disk E.disk (𝟙 C) hw hq
  have hr' := (Complex.normSq_pos.mpr (disk_deriv D.disk B hw)).ne'
  change Complex.normSq (deriv t w) ≠ 0 at hr'
  change hyperbolicSquare hr U E.i (E.a (t w)) = _ at hw''
  rw [hw', hw'', hl, show b w = a w * c (t w) * deriv t w from rfl, Complex.normSq_mul,
    Complex.normSq_mul]
  field_simp

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
