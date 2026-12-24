import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceClassValue
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafVerticalNative

/-! Regularity of the actual integrand off the singular sections. -/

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

open Relative

theorem read_smooth {f : FibreBase → Model d₁} {p : FibreBase} {w : Model d₁ → ℝ}
    (hf : AnalyticAt ℂ f p) (hw : ∀ᶠ q in 𝓝 (f p), ContDiffAt ℝ ∞ w q) :
    ContDiffAt ℝ ∞ (fun q => hessian (Hermitian.J d₁) w
      (fderiv ℝ f q (ver _ 1)) (fderiv ℝ f q (ver _ Complex.I)) (f q)) p := by
  have hd : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q :=
    hf.eventually_analyticAt.mono fun _ hy => hy.contDiffAt.restrict_scalars ℝ
  have hh : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (w ∘ f) q :=
    ((hf.continuousAt.eventually hw).and hd).mono fun _ hy => hy.1.comp _ hy.2
  apply (vertical_smooth_hessian hh.self_of_nhds).congr_of_eventuallyEq
  filter_upwards [hf.eventually_analyticAt, hd.eventually_nhds, hh,
    hf.continuousAt.eventually hw.eventually_nhds] with q hq hq' hs ht
  symm
  apply Relative.local_pull (f := w ∘ f) EventuallyEq.rfl hs ht hq'
  filter_upwards [hq.eventually_analyticAt] with y hy b
  rw [hy.differentiableAt.fderiv_restrictScalars ℝ]
  exact map_smul (fderiv ℂ f y) Complex.I b

theorem kernel_smooth {b : J₁} {f : FibreBase → Model d₁} {p : FibreBase}
    (hf : AnalyticAt ℂ f p) (hp : f p ∈ (source hr b).coordinates.domain)
    (hv : f p ∈ valid hr₁ b) : ContDiffAt ℝ ∞ (sliceKernel μ N b f) p := by
  have h : ∀ᶠ t in 𝓝 (f p), ContDiffAt ℝ ∞ (fun w => Real.log (N.normSq b w)) t := by
    filter_upwards [(valid_open hr₁ b).eventually_mem hv] with t ht
    exact ((N.smooth b).contDiffAt ((valid_open hr₁ b).mem_nhds ht)).log (N.positive b t ht).ne'
  have h' : ∀ᶠ t in 𝓝 (f p), ContDiffAt ℝ ∞ (logMetric μ b) t := by
    filter_upwards [(source hr b).coordinates.isOpen.eventually_mem hp] with t ht
    exact log_smooth μ ht
  exact ((h.self_of_nhds.sub h'.self_of_nhds).comp p
    (hf.contDiffAt.restrict_scalars ℝ)).mul
      ((read_smooth (g := g) (n := n) hf h').add (read_smooth (g := g) (n := n) hf h))

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
