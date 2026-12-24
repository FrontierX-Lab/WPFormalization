import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceReading
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMetricDensity

/-! The actual unweighted vertical term and its smooth compact approximants. -/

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

def sliceKernel (b : J₁) (f : FibreBase → Model d₁) (p : FibreBase) : ℝ :=
  let u := fun w => Real.log (N.normSq b w)
  (u (f p) - logMetric μ b (f p)) *
    (readMetric μ b f p (ver _ 1) (ver _ Complex.I) +
      hessian (Hermitian.J d₁) u (fderiv ℝ f p (ver (Model d₀) 1))
        (fderiv ℝ f p (ver (Model d₀) Complex.I)) (f p))

theorem kernel_stable {b : J₁} (f : FibreBase → Model d₁) {p : FibreBase}
    (hp : f p ∈ valid hr₁ b) :
    ∀ᶠ j in atTop,
      (logMetric (approximation N j) b (f p) - logMetric μ b (f p)) *
      (readMetric μ b f p (ver _ 1) (ver _ Complex.I) +
        readMetric (approximation N j) b f p (ver _ 1) (ver _ Complex.I)) =
        sliceKernel μ N b f p := by
  filter_upwards [approximation_agrees N b hp] with j hj
  have hu : logMetric (approximation N j) b =ᶠ[𝓝 (f p)]
      fun w => Real.log (N.normSq b w) := hj.mono fun _ h => congrArg Real.log h
  exact congrArg₂ (· * ·) (congrArg (· - logMetric μ b (f p)) hu.self_of_nhds)
    (congrArg (readMetric μ b f p (ver _ 1) (ver _ Complex.I) + ·)
      (Relative.congr (Hermitian.J d₁) hu _ _))

theorem over_valid {b l : J₁} {s t : Model d₁} (hs : s ∈ (Upper b).coordinates.domain)
    (ht : t ∈ valid hr₁ l) (ha : Nonempty ((Upper).curve b s ⟶ (Upper).curve l t)) :
    s ∈ valid hr₁ b := by
  change complexify d₁ ((complexify d₁).symm t) ∈ (Upper l).coordinates.domain ∧
    Smooth ((Upper).curve l (complexify d₁ ((complexify d₁).symm t))).prestable.projection at ht
  change complexify d₁ ((complexify d₁).symm s) ∈ (Upper b).coordinates.domain ∧
    Smooth ((Upper).curve b (complexify d₁ ((complexify d₁).symm s))).prestable.projection
  rw [ContinuousLinearEquiv.apply_symm_apply] at ht ⊢
  refine ⟨hs, ?_⟩
  let _ := ht.2
  obtain ⟨a⟩ := ha
  rw [← a.hom_over]
  change Smooth (a.iso.hom ≫ ((Upper).curve l t).prestable.projection)
  infer_instance

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
