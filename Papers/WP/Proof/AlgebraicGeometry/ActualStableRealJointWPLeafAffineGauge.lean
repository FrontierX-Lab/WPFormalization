import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafAffineSquare


/-! Covariance of the logarithmic density and the geodesic curvature. -/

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

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "h₅" => (of_decide_eq_true rfl : 2 < 2 * 0 + 5)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 4
local notation "d₅" => WP.dimension 0 5
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
local notation "J₄" => Hermitian.J d₄
local notation "K" => prodJ (Hermitian.J d₄)
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
open Relative
variable {x : Model d₄} {z : ℂ} {a : B → ℂ} {f g : B → ℝ}
local notation "F" => leafMove a
local notation "D" => fderiv ℝ (leafMove a) (x, z)
local notation "l" => fibreMap a (x, z)

local notation "Ch" => Physical.Liouville.Charts
variable {b : B → ℂ}

theorem leafMove_gauge (ha : AnalyticAt ℂ a (x, z)) (hn : deriv (l) z ≠ 0)
    (hb : ∀ᶠ p in 𝓝 ((F) (x, z)), RegularMap b p)
    (hf : Ch f (b ∘ (F)) (x, z)) (hg : Ch g b ((F) (x, z))) :
    Gauge K f g (F) (x, z) ∧ Real.exp (f (x, z)) =
      Real.exp (g ((F) (x, z))) * |(fderiv ℝ (l) z).det| := by
  let c := fun q : B => fderiv ℂ a q (0, 1)
  have hc : AnalyticAt ℂ c (x, z) :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : B)).analyticAt _).comp ha.fderiv
  have he (q : B) (hq : AnalyticAt ℂ a q) : deriv (fibreMap a q) q.2 = c q := by
    have hh : HasDerivAt (fun w => (q.1, w)) ((0, 1) : B) q.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    exact (hq.differentiableAt.hasFDerivAt.comp_hasDerivAt q.2 hh).deriv
  have hu : AnalyticAt ℂ (F) (x, z) := analyticAt_fst.prod ha
  have hq : ∀ᶠ y in 𝓝 (x, z), Real.exp (f y) = Real.exp (g ((F) y)) *
      Complex.normSq (c y) := by
    filter_upwards [leafMove_near ha hn, log_recovered hf,
      hu.continuousAt.eventually (hb.and (log_recovered hg))] with y hy h₁ h₂
    rw [h₁, h₂.2, (leafMove_regular hy.1 hy.2 h₂.1).2, Real.exp_add,
      Real.exp_log (Complex.normSq_pos.mpr hy.2), he y hy.1]
  refine ⟨gauge_of_density hc hq, ?_⟩
  have hl : AnalyticAt ℂ (l) z := ha.comp (analyticAt_const.prod analyticAt_id)
  rw [hq.self_of_nhds, hl.differentiableAt.fderiv_restrictScalars ℝ, Plane.determinant,
    ← he _ ha]
  rfl

theorem leafMove_residual (ha : AnalyticAt ℂ a (x, z)) (hn : deriv (l) z ≠ 0)
    (hb : ∀ᶠ p in 𝓝 ((F) (x, z)), RegularMap b p)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h₁ : Ch f (b ∘ (F)) (x, z)) (h₂ : Ch g b ((F) (x, z)))
    (u v : Model d₄) :
    residual J₄ f u v (x, z) = residual J₄ g u v ((F) (x, z)) := by
  obtain ⟨he, hc⟩ := leafMove_gauge ha hn hb h₁ h₂
  have hq := leafMove_square ha hf hg he u v
  have hs := coefficient_square J₄ hf u v (x, z) (hyperbolic_chart hf (metric_of_chart h₁))
  have ht := coefficient_square J₄ hg u v ((F) (x, z)) (hyperbolic_chart hg (metric_of_chart h₂))
  dsimp only at hs ht
  apply mul_left_cancel₀ (show (-4 : ℝ) * Real.exp (f (x, z)) ≠ 0 from
    mul_ne_zero (by norm_num) (Real.exp_pos _).ne')
  rw [← hs, hc]
  change 2 * π ^ 2 * twoTwo (hessian K f) (hessian K f) (hor u) (hor v) A₄ B₄ (x, z) = _
  change 2 * π ^ 2 * twoTwo (hessian K g) (hessian K g) (hor u) (hor v) A₄ B₄
    ((F) (x, z)) = _ at ht
  rw [hq, mul_left_comm, ht]
  ring


end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
