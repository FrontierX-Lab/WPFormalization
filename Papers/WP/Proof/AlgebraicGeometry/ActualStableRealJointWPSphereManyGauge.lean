import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyAffineSquare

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
namespace Drop.Several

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
    filter_upwards [Many.leafMove_near ha hn, log_recovered hf,
      hu.continuousAt.eventually (hb.and (log_recovered hg))] with y hy h₁ h₂
    rw [h₁, h₂.2, (Many.leafMove_regular hy.1 hy.2 h₂.1).2, Real.exp_add,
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
    (u v : Model m) :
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


theorem leafMove_laplacian (ha : AnalyticAt ℂ a (x, z)) (hn : deriv (l) z ≠ 0)
    (hb : ∀ᶠ p in 𝓝 ((F) (x, z)), RegularMap b p)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h₁ : Ch f (b ∘ (F)) (x, z)) (h₂ : Ch g b ((F) (x, z)))
    (u v : Model m) :
    hessian Radial.J (Relative.restrict x (residual J₄ f u v)) 1 Complex.I z =
      |(fderiv ℝ (l) z).det| *
        hessian Radial.J (Relative.restrict x (residual J₄ g u v)) 1 Complex.I ((l) z) := by
  let A := Relative.restrict x (residual J₄ f u v)
  let C := Relative.restrict x (residual J₄ g u v)
  have hA : ContDiff ℝ ∞ A :=
    (residual_smooth J₄ hf u v).comp (contDiff_const.prodMk contDiff_id)
  have hC : ContDiff ℝ ∞ C :=
    (residual_smooth J₄ hg u v).comp (contDiff_const.prodMk contDiff_id)
  have hl : AnalyticAt ℂ (l) z := ha.comp (analyticAt_const.prod analyticAt_id)
  have he : A =ᶠ[𝓝 z] C ∘ (l) := by
    have ht : Tendsto (fun w => (x, w)) (𝓝 z) (𝓝 (x, z)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hh : Tendsto ((F) ∘ fun w => (x, w)) (𝓝 z) (𝓝 ((F) (x, z))) :=
      (show AnalyticAt ℂ (F) (x, z) from analyticAt_fst.prod ha).continuousAt.tendsto.comp ht
    filter_upwards [ht.eventually (Many.leafMove_near ha hn), hh.eventually hb.eventually_nhds,
      ht.eventually h₁.eventually_nhds, hh.eventually h₂.eventually_nhds] with w hw hw' h₃ h₄'
    exact leafMove_residual hw.1 hw.2 hw' hf hg h₃ h₄' u v
  have hs : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (l) y :=
    hl.eventually_analyticAt.mono fun _ hy => hy.contDiffAt.restrict_scalars ℝ
  have hc : ∀ᶠ y in 𝓝 z, ∀ t, fderiv ℝ (l) y (Radial.J t) = Radial.J (fderiv ℝ (l) y t) := by
    filter_upwards [hl.eventually_analyticAt] with y hy t
    rw [hy.differentiableAt.fderiv_restrictScalars ℝ]
    exact (fderiv ℂ (l) y).map_smul Complex.I t
  change hessian Radial.J A 1 Complex.I z =
    |(fderiv ℝ (l) z).det| * hessian Radial.J C 1 Complex.I ((l) z)
  rw [Relative.pull he hA hC hs hc, hl.differentiableAt.fderiv_restrictScalars ℝ,
    ← read_hessian Radial.J hC]
  exact Density.area ((extDeriv (dc Radial.J C) ((l) z)).toAlternatingMap) (fderiv ℂ (l) z)


end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
