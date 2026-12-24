import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafCompleteCusp

/-! Moving logarithmic densities are complete at their translated origin on each nearby fibre. -/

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


open WP.Geometry.Prestable Physical.Boundary Surface Forget.Fibre Physical.Liouville
  Moving.FibreIntegral Metric

local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)
local notation "Q₁" => domains hr₁

variable {hr} (N : InteriorSource hr) (U : UniformizesCurves hr)
    {i : Index (families hr)} {x y : Model (WP.dimension g n)}
local notation "Y" => Pieces.curve (domains hr) i x
local notation "Y'" => Pieces.curve (domains hr) i y
local notation "B" => Model d₀ × ℂ
local notation "coords" => FramedChart.coordinates (domains hr i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains hr) i)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
local notation "Z" => (ver (Model d₀) 1, ver (Model d₀) Complex.I)
variable (hx : x ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget hr) ((domains hr).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₀ hx D₀ (atlas hr) (atlas hr₁)
local notation "H" => Patch.familyPoint (D) R₀ hx D₀ (atlas hr) (atlas hr₁)

variable (σ : Model (WP.dimension g n) → ℂ)
    (ha : AnalyticAt ℂ σ x) (hz : σ x = 0)
    (ho : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), p.2 ≠ σ p.1 → offSection hx S k p)
local notation "centre" => (x, (0 : ℂ))
local notation "reg" => centredLog N hx S k σ

open scoped Classical in
theorem translated_cusp (y : Model d₀)
    (hc : CompleteCusp (fun w => if w = σ y then 0 else leafLog N hx S k (y, w)) (σ y)) :
    CompleteCusp (fun w => (reg) (y, w)) 0 := by
  let δ := fun w => σ y + w
  have ha' (w) : AnalyticAt ℂ δ w := analyticAt_const.add analyticAt_id
  have hd (w) : deriv δ w = 1 := by
    exact ((hasDerivAt_id' w).const_add (σ y)).deriv
  have ht : δ 0 = σ y := add_zero _
  have hs : CompleteCusp (fun w => if w = σ y then 0 else leafLog N hx S k (y, w)) (δ 0) := by
    rw [ht]
    exact hc
  refine complete_pull (ha' 0) (by rw [hd]; exact one_ne_zero) hs ?_ ?_
  · rw [centredLog, ite_eq_left rfl]
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hn : w ≠ 0 := hw
  have hh : δ w ≠ σ y := fun h => hn (add_left_cancel (h.trans ht.symm))
  rw [centredLog, ite_eq_right hn, ite_eq_right hh, hd,
    show Complex.normSq 1 = 1 by simp, Real.log_one, add_zero]

include ha hz ho in
theorem centred_cusp (hN : ∀ i z, z ∈ valid hr₁ i → N.normSq i z = hyperbolicSquare hr U i z)
    (t : Fin n) (ht : ∀ᶠ y in 𝓝 x, (H) (y, σ y) = (coords).point y ≫ (oldMark) t) :
    ∀ᶠ y in 𝓝 x, CompleteCusp (fun w => (reg) (y, w)) 0 := by
  have h₀ : (0 : ℂ) ∈ closedBall 0 (S.disk k).r := mem_closedBall_self (S.disk k).pos.le
  have hm := S.regular_slices R₀ hx D₀ (atlas hr) (atlas hr₁)
  have h₁ := (D).observes_near R₀ hx D₀ (atlas hr) (atlas hr₁) h₀
  have h₂ := ((D).sheet_near R₀ hx D₀ (atlas hr) (atlas hr₁) h₀).1
  have hy := ha.continuousAt.tendsto
  rw [hz] at hy
  have hg : Tendsto (fun y => (y, σ y)) (𝓝 x) (𝓝 (centre)) := tendsto_id.prodMk_nhds hy
  filter_upwards [ht, hm, Patch.smooth_near hx inferInstance, hg.eventually ho.eventually_nhds,
    hg.eventually h₁.eventually_nhds, hg.eventually h₂.eventually_analyticAt,
    hy.eventually (ball_mem_nhds _ (S.disk k).small.pos)] with y ht' hm' hs ho' hp hl hb
  let _ := hs.2
  apply translated_cusp N hx S k σ
  refine leaf_cusp N U hx S k hN hs.1 hm' hb t ht' hl hp ?_
  have hu : Tendsto (fun w => (y, w)) (𝓝[≠] (σ y)) (𝓝 (y, σ y)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, hu.eventually ho'] with w hw hw'
  exact hw' hw

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
