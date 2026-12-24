import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowNull

/-! Holomorphic changes of the fibre variable transport the horizontal lift. -/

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

theorem horizontal_map (ha : AnalyticAt ℂ a (x, z)) (hn : deriv (l) z ≠ 0)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : Gauge K f g (F) (x, z))
    (hf₀ : Equation Z₄ (asComplex f) (x, z))
    (hg₀ : Equation Z₄ (asComplex g) ((F) (x, z))) :
    D (v, (Λ f) (x, z)) = (v, (Λ g) ((F) (x, z))) := by
  have hb : AnalyticAt ℂ (F) (x, z) := analyticAt_fst.prod ha
  have hd : ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ (F) p :=
    hb.eventually_analyticAt.mono fun _ hp => hp.contDiffAt.restrict_scalars ℝ
  have hc : ∀ᶠ p in 𝓝 (x, z), ∀ w, fderiv ℝ (F) p (K w) = K (fderiv ℝ (F) p w) := by
    filter_upwards [hb.eventually_analyticAt] with p hp w
    rw [hp.differentiableAt.fderiv_restrictScalars ℝ]
    exact map_smul (fderiv ℂ (F) p) Complex.I w
  obtain ⟨ht, hu⟩ := Several.leafMove_differential ha
  let p := (x, z)
  let w := (D (v, (Λ f) p)).2
  have hh : D (v, (Λ f) p) = (v, w) := Prod.ext (ht _) rfl
  let M := (w - (Λ g) ((F) p)) * area (asComplex g) ((F) p)
  have hnull (t : ℂ) : (conj t * M).im = 0 := by
    let u := t / deriv (l) z
    have he₀ : fderiv ℂ (l) z u = t := by
      rw [← mul_one u, ← smul_eq_mul, map_smul, smul_eq_mul]
      exact div_mul_cancel₀ t hn
    have hp := gauge_pull he hf hg hd hc (v, (Λ f) p) (ver (Model m) u)
    rw [hu, he₀, hh, vertical_test hf hf₀, vertical_test hg hg₀] at hp
    have hh₀ : (conj t * M).im / π = 0 := hp.symm.trans (by simp [p])
    exact (div_eq_zero_iff.mp hh₀).resolve_right Real.pi_pos.ne'
  have hM : M = 0 := by
    have h₁ := hnull 1
    have h₂ := hnull Complex.I
    apply Complex.ext
    · simpa using h₂
    · simpa using h₁
  have h₁ := sub_eq_zero.mp ((mul_eq_zero.mp hM).resolve_right (area_ne _ _))
  exact hh.trans (Prod.ext rfl h₁)

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
