import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafAffineGauge


/-! The fibre Laplacian of the invariant residual is an area density. -/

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

theorem leafMove_laplacian (ha : AnalyticAt ℂ a (x, z)) (hn : deriv (l) z ≠ 0)
    (hb : ∀ᶠ p in 𝓝 ((F) (x, z)), RegularMap b p)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h₁ : Ch f (b ∘ (F)) (x, z)) (h₂ : Ch g b ((F) (x, z)))
    (u v : Model d₄) :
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
    filter_upwards [ht.eventually (leafMove_near ha hn), hh.eventually hb.eventually_nhds,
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


end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
