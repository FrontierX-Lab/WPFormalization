import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreNativeReading

/-! The native fibre density agrees off the puncture with the actual Deligne correction. -/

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

theorem native_agrees (hN : ∀ i z, z ∈ valid hr₁ i → N.normSq i z = hyperbolicSquare hr U i z)
    (hx : x ∈ smoothOpen hr i) (S : Sys) (k : Fin S.size) {z : ℂ} (hn : z ≠ 0) :
    interiorDensity μ N hx S k z = rawDensity μ U hx S k z := by
  let _ := hx.2
  have hw : (variationPartition hx S).wt k z = S.weight k k z :=
    S.family_weight R₀ hx.1 D₀ (atlas hr) (atlas hr₁) k k z
  rw [interiorDensity, rawDensity, hw]
  by_cases hs : S.weight k k z = 0
  · rw [hs, zero_mul, zero_mul]
  have hz : z ∈ Metric.ball (0 : ℂ) (S.disk k).r :=
    Metric.ball_subset_ball (S.disk k).small_lt.le (S.weight_inner k (subset_closure
      (show z ∈ Function.support (S.weight k k) from hs)))
  have hd := Metric.ball_subset_closedBall hz
  have ho : ∀ j, (S.disk k).point z ≠ (Y).prestable.marks j :=
    fun j h => hn ((S.patch k).isolated _ hd j h)
  let L := (S.patch k).sheet R₀ hx.1 D₀ (atlas hr) (atlas hr₁)
  let G (w : ℂ) := (c₀ x,w)
  let B := ContinuousLinearMap.inr ℝ (Model d₀) ℂ
  have hg : HasFDerivAt G B z := by
    simpa [G,B,ContinuousLinearMap.inr] using
      (hasFDerivAt_const (𝕜 := ℝ) (c₀ x) z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have heq : L ∘ G =ᶠ[𝓝 z] (S.patch k).a := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w h
    exact (S.patch k).sheet_at R₀ hx.1 D₀ (atlas hr) (atlas hr₁) (Metric.ball_subset_closedBall h)
  have hl : AnalyticAt ℂ L (G z) :=
    ((S.patch k).sheet_near R₀ hx.1 D₀ (atlas hr) (atlas hr₁) hd).1
  have hc := (hl.differentiableAt.restrictScalars ℝ).hasFDerivAt.comp z hg
  have hh := (hc.congr_of_eventuallyEq heq.symm).fderiv
  have hp := native_reading N (S.patch k) U hN hz ho
  rw [hh] at hp
  have he : hessian (Hermitian.J d₁) (fun y => Real.log (N.normSq (S.patch k).i y))
      (fderiv ℝ L (G z) (ver (Model d₀) 1)) (fderiv ℝ L (G z) (ver (Model d₀) Complex.I))
        ((S.patch k).a z) = Real.exp (hyperbolicLog hr U (S.disk k) z) / π := hp
  rw [(S.patch k).sheet_at R₀ hx.1 D₀ (atlas hr) (atlas hr₁) hd, ← he]
  exact congrArg (fun t => S.weight k k z * ((Real.log t - logMetric μ (S.patch k).i
    ((S.patch k).a z)) * (S.verticalReading R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ k z +
      hessian (Hermitian.J d₁) (fun y => Real.log (N.normSq (S.patch k).i y))
        (fderiv ℝ L (G z) (ver (Model d₀) 1)) (fderiv ℝ L (G z) (ver (Model d₀) Complex.I))
        ((S.patch k).a z)))) (hN _ _ (patch_valid (S.patch k) hz ho))

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
