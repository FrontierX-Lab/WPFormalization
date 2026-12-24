import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafAffineTrace


/-! The trace of the derivative wedge under an analytic fibre substitution. -/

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

open scoped Matrix.Norms.Elementwise
open Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods.Reflection

theorem trace_affine_linear (P Q : ℂ →L[ℝ] Mat) (L : ℂ →L[ℂ] ℂ) :
    traceWedge (P ∘ L) (Q ∘ L) =
      |(L.restrictScalars ℝ).det| * traceWedge P Q := by
  have hv (R : ℂ →L[ℝ] Mat) (w : ℂ) :
      R w = w.re • R 1 + w.im • R Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  have hi : L Complex.I = Complex.I * L 1 := by simpa using L.map_smul Complex.I (1 : ℂ)
  simp only [traceWedge, Function.comp_apply, hv P (L 1), hv P (Complex.I * L 1),
    hv Q (L 1), hv Q (Complex.I * L 1), trace_add_left, trace_add, trace_smul_left, trace_smul,
    hi, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Plane.determinant,
    Complex.normSq_apply]
  ring

theorem trace_affine_comp {P Q : ℂ → Mat} {t : ℂ → ℂ} (ht : AnalyticAt ℂ t z)
    (hp : DifferentiableAt ℝ P (t z)) (hq : DifferentiableAt ℝ Q (t z)) :
    traceWedge (fderiv ℝ (P ∘ t) z) (fderiv ℝ (Q ∘ t) z) =
      |(fderiv ℝ t z).det| * traceWedge (fderiv ℝ P (t z)) (fderiv ℝ Q (t z)) := by
  have hr := ht.differentiableAt.restrictScalars ℝ
  rw [fderiv_comp z hp hr, fderiv_comp z hq hr, ht.differentiableAt.fderiv_restrictScalars ℝ]
  exact trace_affine_linear _ _ _

theorem marked_affine_trace (ha : AnalyticAt ℂ a (x, z)) (hn : deriv (l) z ≠ 0)
    (hb : ∀ᶠ p in 𝓝 ((F) (x, z)), RegularMap b p)
    (he : f =ᶠ[𝓝 (x, z)] poincareLog (b ∘ (F))) (u v : Model d₄) :
    traceWedge (fderiv ℝ (markedCurrent J₄ b x u ∘ (l)) z)
      (fderiv ℝ (markedCurrent J₄ b x v ∘ (l)) z) =
      traceWedge (deformation J₄ f u (x, z)) (deformation J₄ f v (x, z)) := by
  have hr : ∀ᶠ p in 𝓝 (x, (l) z), RegularMap b p := hb
  obtain ⟨_, h⟩ := marked_current J₄ hr
  have hl : AnalyticAt ℂ (l) z := ha.comp (analyticAt_const.prod analyticAt_id)
  rw [trace_affine_comp hl ((h u).2.1.differentiableAt (by simp))
    ((h v).2.1.differentiableAt (by simp)), marked_wedge J₄ hr,
    leafMove_trace ha hn hb he]
  rfl


end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
