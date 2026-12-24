import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceNear
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneBound

/-! Pass local smoothness of the fixed system integrals to the actual interior potential. -/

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

open Surface
variable (U : UniformizesCurves hr)

theorem interior_from_fixed
    (hN : ∀ b z, z ∈ valid hr₁ b → N.normSq b z = hyperbolicSquare hr U b z)
    (hv : ∀ k, ∀ᶠ y in 𝓝 (c₀ x), Integrable (fun z => weightedKernel μ N hx S k (y, z))) :
    ∀ᶠ y in 𝓝 x, interiorValue μ N hW i y =
      deligneValue μ hW i y +
        2 * π ^ 2 * ∑ k, ∫ z, weightedKernel μ N hx S k (c₀ y, z) := by
  filter_upwards [weighted_near μ N hx S, (smooth_open hr i).eventually_mem hx,
    (c₀).continuous.continuousAt.eventually (eventually_all.mpr hv)] with y hh hy h
  let _ := hy.2
  obtain ⟨T⟩ := disk_system hr ((domains hr).curve i (c₀ y))
  have ht := native_integrable μ N U hN hy T
  rw [interior_formula μ N hW hy T ht, hh hy T h ht]

theorem smooth_from_fixed
    (hN : ∀ b z, z ∈ valid hr₁ b → N.normSq b z = hyperbolicSquare hr U b z)
    (hμ : ContDiffAt ℝ ∞ (deligneValue μ hW i) x)
    (hv : ∀ k, ∀ᶠ y in 𝓝 (c₀ x), Integrable (fun z => weightedKernel μ N hx S k (y, z)))
    (hs : ∀ k, ContDiffAt ℝ ∞ (fun y => ∫ z, weightedKernel μ N hx S k (y, z)) (c₀ x)) :
    ContDiffAt ℝ ∞ (interiorValue μ N hW i) x := by
  apply ContDiffAt.congr_of_eventuallyEq _ (interior_from_fixed μ N hW hx S U hN hv)
  exact hμ.add (contDiffAt_const.mul (ContDiffAt.sum fun k _ =>
    (hs k).comp x (c₀).contDiff.contDiffAt))

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
