import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceWeights

/-! Comparison with a fresh central disk system on every nearby smooth curve. -/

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

theorem weighted_near :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ smoothOpen hr i,
      ∀ T : Forget.Fibre.System (forget hr) ((domains hr).curve i (c₀ y)),
      (∀ k, Integrable (fun z => weightedKernel μ N hx S k (c₀ y, z))) →
      (∀ l, Integrable (interiorDensity μ N hy T l)) →
      (∑ k, ∫ z, weightedKernel μ N hx S k (c₀ y, z)) =
        ∑ l, ∫ z, interiorDensity μ N hy T l z := by
  let _ := hx.2
  have hu := (c₀).continuous.tendsto x
  filter_upwards [hu.eventually (S.regular_slices R₀ hx.1 D₀ (atlas hr) (atlas hr₁)),
    hu.eventually (S.complete_slices R₀ hx.1 D₀ (atlas hr) (atlas hr₁)),
    hu.eventually (S.slice_arrows R₀ hx.1 D₀ (atlas hr) (atlas hr₁))]
    with y h hC ha
  intro hy T hf hg
  let _ := hy.2
  let h' := T.regular_centre R₀ hy.1 D₀ (atlas hr) (atlas hr₁)
  let f := fun k z => sliceKernel μ N (pos k) (L k) (c₀ y, z)
  let g := fun l z => sliceKernel μ N (T.patch l).i
    ((T.patch l).sheet R₀ hy.1 D₀ (atlas hr) (atlas hr₁)) (c₀ y, z)
  refine h.split_slices h' (sliceWeights hx S (c₀ y)) (variationPartition hy T)
    (hC h) (T.complete_centre R₀ hy.1 D₀ (atlas hr) (atlas hr₁)) f g hf hg ?_
  intro k l z hz hn
  obtain ⟨hk, hi, hq⟩ := ha h hy.1 hy.2 T k l z hz
  have ht := ball_subset_closedBall
    (ball_subset_ball (T.disk l).small_lt.le (h.transfer hy.1 T k l hz).1)
  exact kernel_change μ N hy T l (L k) hk (h.analytic hy.1 T k l hz) hi ht hn hq

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
