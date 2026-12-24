import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceRegularKernel

/-! Regularity at every ordinary point of a centred disk. -/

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

local notation "FibreBase" => Model d₀ × ℂ
local notation "Upper" => domains hr₁
open Metric

variable (hx : x ∈ smoothOpen hr i)
  (S : Forget.Fibre.System (forget hr) ((domains hr).curve i (complexify _ x)))
local notation "C" => motion S R₀ (And.left hx) D₀ (atlas hr) (atlas hr₁)
local notation "L" a:max =>
  Patch.sheet (System.patch S a) R₀ (And.left hx) D₀ (atlas hr) (atlas hr₁)
local notation "pos" a:max => Patch.i (System.patch S a)

theorem at_ordinary (k : Fin S.size) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) (S.disk k).r)
    (hne : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) :
    letI := hx.2
    (S.patch k).sheet R₀ hx.1 D₀ (atlas hr) (atlas hr₁) (c₀ x, z) ∈
      valid hr₁ (S.patch k).i := by
  let _ := hx.2
  let D := S.patch k
  let B := Vertical.overPoint (forget hr) D.i D.u (D.lands z) (D.projects z hz)
  have hB : B.point = D.disk.point z := D.position z hz
  have : IsIso B.contract :=
    B.unchanged (fun t ht => hne t (hB.symm.trans ht))
  have hu : Smooth B.source.prestable.projection := by
    rw [← B.over_base]
    infer_instance
  rw [(S.patch k).sheet_at R₀ hx.1 D₀ (atlas hr) (atlas hr₁) hz]
  change complexify d₁ ((complexify d₁).symm (D.a z)) ∈
      (domains hr₁ D.i).coordinates.domain ∧
    Smooth ((domains hr₁).curve D.i
      (complexify d₁ ((complexify d₁).symm (D.a z)))).prestable.projection
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨((select hr).choose D.i).inside (D.lands z), hu⟩

theorem ordinary_smooth (k : Fin S.size) {z : ℂ}
    (hn : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t ∨ z ≠ 0) :
    ∀ᶠ p in 𝓝 (c₀ x, z), ContDiffAt ℝ ∞ (weightedKernel μ N hx S k) p := by
  let _ := hx.2
  by_cases hs : (c₀ x, z) ∈ tsupport ((C).weight k k)
  · have hz := ball_subset_closedBall
      (ball_subset_ball (S.disk k).small_lt.le ((C).inner k hs))
    have hv := at_ordinary hx S k hz (fun t ht =>
      ((hn t).resolve_left (not_not.mpr ht)) ((S.patch k).isolated z hz t ht))
    obtain ⟨hl, hp⟩ := (S.patch k).sheet_near R₀ hx.1 D₀ (atlas hr) (atlas hr₁) hz
    filter_upwards [hl.eventually_analyticAt, hp, hl.continuousAt.eventually
      ((valid_open hr₁ _).eventually_mem hv)] with p hq ht hu
    exact ((C).smooth k k).contDiffAt.mul (kernel_smooth μ N hq ht.1 hu)
  filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hs).eventually_nhds] with p hp
  apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [hp] with q hq
  exact (congrArg (· * sliceKernel μ N (pos k) (L k) q) hq).trans (zero_mul _)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
