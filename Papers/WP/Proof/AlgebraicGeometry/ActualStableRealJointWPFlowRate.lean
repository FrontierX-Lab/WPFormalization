import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowHorizontal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowVelocity

/-! Invariance of the velocity and its normalized complex derivative under reparametrization. -/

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
namespace Drop.Genus
open Drop.Several
open scoped ComplexConjugate

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
variable {m : ℕ}
local notation "B" => Model m × ℂ
local notation "J₄" => Hermitian.J m
local notation "K" => prodJ (Hermitian.J m)
local notation "A₄" => ver (Model m) 1
local notation "B₄" => ver (Model m) Complex.I
local notation "Z₄" => (A₄, B₄)
open Relative
variable {x : Model m} {z : ℂ} {a : Model m × ℂ → ℂ} {f g : Model m × ℂ → ℝ}
local notation "F" => Many.leafMove a
local notation "D" => fderiv ℝ (Many.leafMove a) (x, z)
local notation "l" => fibreMap a (x, z)

local notation "Ch" => Physical.Liouville.Charts
variable {b : Model m × ℂ → ℂ}



variable (v : Model m)
local notation "Λ" f:max => Liouville.lift Z₄ (basePair J₄ v) (asComplex f)

theorem velocity_transfer (ha : AnalyticAt ℂ a (x, z)) (hn : deriv (l) z ≠ 0)
    (hb : ∀ᶠ p in 𝓝 ((F) (x, z)), RegularMap b p)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h₁ : Ch f (b ∘ (F)) (x, z)) (h₂ : Ch g b ((F) (x, z))) :
    horizontalVelocity v (b ∘ (F)) f (x, z) =
      horizontalVelocity v b g ((F) (x, z)) := by
  have hh : AnalyticAt ℂ (F) (x, z) := analyticAt_fst.prod ha
  have he := (Several.leafMove_gauge ha hn hb h₁ h₂).1
  have ht := horizontal_map v ha hn hf hg he
    (hyperbolic_chart hf (metric_of_chart h₁)) (hyperbolic_chart hg (metric_of_chart h₂))
  unfold horizontalVelocity rd
  rw [fderiv_comp (x, z) (hb.self_of_nhds.1.differentiableAt (by simp))
    (hh.differentiableAt.restrictScalars ℝ), ContinuousLinearMap.comp_apply, ht]

theorem rate_transfer (ha : AnalyticAt ℂ a (x, z)) (hn : deriv (l) z ≠ 0)
    (hb : ∀ᶠ p in 𝓝 ((F) (x, z)), RegularMap b p)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h₁ : Ch f (b ∘ (F)) (x, z)) (h₂ : Ch g b ((F) (x, z))) :
    dz Z₄ (horizontalVelocity v (b ∘ (F)) f) (x, z) / dz Z₄ (b ∘ (F)) (x, z) =
      dz Z₄ (horizontalVelocity v b g) ((F) (x, z)) / dz Z₄ b ((F) (x, z)) := by
  have hh : AnalyticAt ℂ (F) (x, z) := analyticAt_fst.prod ha
  have he : horizontalVelocity v (b ∘ (F)) f =ᶠ[𝓝 (x, z)] horizontalVelocity v b g ∘ (F) := by
    filter_upwards [Many.leafMove_near ha hn,
      hh.continuousAt.eventually hb.eventually_nhds, h₁.eventually_nhds,
      hh.continuousAt.eventually h₂.eventually_nhds] with q hq hb' h₁' h₂'
    exact velocity_transfer v hq.1 hq.2 hb' hf hg h₁' h₂'
  rw [dz_congr he, dz_leaf ha (velocity_smooth v hb hg), dz_leaf ha hb.self_of_nhds.1,
    mul_div_mul_left _ _ hn]

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
