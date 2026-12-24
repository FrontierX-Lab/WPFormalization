import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyTrace
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyBranchTrace

/-! The exact trace density on a logarithmic cusp strip. -/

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
open Surface.Sphere.Universal
variable {qₙ : ℕ}
local notation "h₄" => stable_count qₙ
local notation "h₅" => stable_count (qₙ + 1)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 (qₙ + 3)
local notation "d₅" => WP.dimension 0 (qₙ + 4)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
local notation "V₄" => RealModel (WP.dimension 0 (qₙ + 3))
local notation "c₄" => complexify (WP.dimension 0 (qₙ + 3))
local notation "J₄" => Hermitian.J (WP.dimension 0 (qₙ + 3))
local notation "W₄" => Deck (Subtype.val (actualWPReference 0 (qₙ + 3) h₄))
variable {i : Index (families (stable_count qₙ))} {u : RealModel (WP.dimension 0 (qₙ + 3))}
local notation "Y" => Pieces.curve (domains (stable_count qₙ)) i (c₄ u)
variable [Smooth ((domains (stable_count qₙ)).curve i
    (complexify (WP.dimension 0 (qₙ + 3)) u)).prestable.projection]
    (flow : Many.MarkedFlow (stable_count qₙ) i u)
    (h : Many.MarkedFlow.Control (stable_count qₙ) i flow)
    (hx : complexify (WP.dimension 0 (qₙ + 3)) u ∈ (domains (stable_count qₙ) i).coordinates.domain)
    (S : Forget.Fibre.System (forget (stable_count qₙ))
      ((domains (stable_count qₙ)).curve i (complexify (WP.dimension 0 (qₙ + 3)) u)))
    (k : Fin S.size) {z : ℂ}

open Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Reflection
local notation "φ₄" => leafLog (markedSphereMetric h₄) hx S k
local notation "G₄" p:max => Pieces.curve (domains (stable_count qₙ)) i (Prod.fst p)

open scoped Matrix.Norms.Elementwise MatrixGroups UpperHalfPlane
open Physical.Holonomy.Goldman.Periods.Filling.Developing
local notation "𝔻₀" => ball (0 : ℂ) 1
local notation "Jv" s:max => SmoothCurves.rotation (WP.dimension 0 (qₙ + 3)) s

theorem lift_trace_log {v : ℂ} {b : ℂ → ℂ} (hb : AnalyticAt ℂ b v) (hd : b v ∈ 𝔻₀)
    (he : ∀ᶠ w in 𝓝 v, flow.projection (b w) = parametrization h₄ (S.disk k) (Complex.exp w))
    (hz : Complex.exp v ∈ ball (0 : ℂ) (S.disk k).small.r) (s : V₄) :
    traceWedge (fderiv ℝ (flow.Z h s ∘ b) v) (fderiv ℝ (flow.Z h (Jv s) ∘ b) v) =
      Real.exp v.re ^ 2 *
        traceWedge (deformation J₄ φ₄ (c₄ s) (c₄ u, Complex.exp v))
          (deformation J₄ φ₄ (J₄ (c₄ s)) (c₄ u, Complex.exp v)) := by
  have h₁ := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have ho : ∀ j, (S.disk k).point (Complex.exp v) ≠ (Y).prestable.marks j :=
    fun j hj => Complex.exp_ne_zero v ((S.patch k).isolated _ h₁ j hj)
  obtain ⟨a, ha, ha', hp, hq⟩ := lift_trace flow h hx S k hz ho
  have hE : AnalyticAt ℂ Complex.exp v := analyticAt_id.cexp
  have hl : flow.projection ∘ b =ᶠ[𝓝 v] flow.projection ∘ (a ∘ Complex.exp) := by
    filter_upwards [he, hE.continuousAt.eventually hp] with w hw hh
    exact hw.trans hh.symm
  have hh (t) : DifferentiableAt ℝ (flow.Z h t ∘ a) (Complex.exp v) :=
    (((flow.Z_smooth h t).contDiffAt (isOpen_ball.mem_nhds ha')).differentiableAt
      (by simp)).comp _ (ha.differentiableAt.restrictScalars ℝ)
  have ht : |(fderiv ℝ Complex.exp v).det| = Real.exp v.re ^ 2 := by
    rw [hE.differentiableAt.fderiv_restrictScalars ℝ, Plane.determinant,
      show fderiv ℂ Complex.exp v 1 = Complex.exp v from (Complex.hasDerivAt_exp v).deriv,
       Complex.normSq_eq_norm_sq, Complex.norm_exp]
  have hj : c₄ (Jv s) = J₄ (c₄ s) := complex_rotation s
  rw [flow.Z_branch h (ha.comp hE) ha' hb hd hl, ← Function.comp_assoc, ← Function.comp_assoc,
    trace_affine_comp hE (hh s) (hh (Jv s)), hq, hj, ht]


end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
