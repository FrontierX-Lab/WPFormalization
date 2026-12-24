import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvaturePeriodCompatible
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralResidualCancel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesFour
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspSubGreen

/-! Stokes for every pair of marked deformation directions. -/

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
open Physical.Liouville Moving.FibreIntegral Metric Surface.Sphere.Universal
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
local notation "Y" => Pieces.curve (domains h₄) i (c₄ u)
variable [Smooth ((domains (stable_count qₙ)).curve i
    (complexify (WP.dimension 0 (qₙ + 3)) u)).prestable.projection]
    (flow : Many.MarkedFlow (stable_count qₙ) i u)
    (hx : complexify (WP.dimension 0 (qₙ + 3)) u ∈
      (domains (stable_count qₙ) i).coordinates.domain)
    (S : Forget.Fibre.System (forget (stable_count qₙ))
      ((domains (stable_count qₙ)).curve i (complexify (WP.dimension 0 (qₙ + 3)) u)))
    (k : Fin S.size) {z : ℂ}

open Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Reflection
local notation "φ₄" => leafLog (markedSphereMetric h₄) hx S k
local notation "G₄" p:max => Pieces.curve (domains h₄) i (Prod.fst p)

open scoped Matrix.Norms.Elementwise


open Physical.Liouville.Puncture
local notation "𝔻" => ball (0 : ℂ) 1
variable (v₁ v₂ : RealModel (WP.dimension 0 (qₙ + 3)))
local notation "e₀" => c₄ v₁
local notation "r₀" => c₄ v₂
local notation "pm" a:max => parametrization h₄ (System.disk S a)
local notation "pr₀" => Many.MarkedFlow.projection flow
local notation "Λ" a:max => leafLog (markedSphereMetric h₄) hx S a
variable (F H : ℂ → Mat) (f : ℂ → ℝ)
local notation "β" a:max => traceOn 𝔻 pr₀ (pm a) F H f
local notation "τ" a:max b:max =>
  Forget.Fibre.Disk.change (Forget.Fibre.Disk.small (System.disk S a))
  (Forget.Fibre.Disk.small (System.disk S b))

theorem trace_stokes
    (hl : liftsForm 𝔻 pr₀ F H f) (hc : TraceCharts flow hx S v₁ v₂ F H)
    (hF : ∀ w ∈ 𝔻, ContDiffAt ℝ ∞ F w)
    (hH : ∀ w ∈ 𝔻, ContDiffAt ℝ ∞ H w) (hf : ∀ w ∈ 𝔻, ContDiffAt ℝ ∞ f w)
    (r : Fin (qₙ + 3) → ℝ)
    (hp : ∀ a t, (S.disk a).point 0 = (Y).prestable.marks t →
      ∃ ε > 0, Tendsto (fun n : ℕ => ∫ w in ball (0 : ℂ) ε,
        Plane.exterior (annulus (n + 1)) (β a) w) atTop (𝓝 (r t))) :
    nativeTrace hx S e₀ r₀ = -∑ t, r t := by
  have hh (a w) (hw : w ∈ ball (0 : ℂ) (S.disk a).small.r)
      (ho : ∀ t, (S.disk a).point w ≠ (Y).prestable.marks t) :
      ContDiffAt ℝ ∞ (β a) w ∧ Plane.curl (β a) w = chartTrace hx S a v₁ v₂ w := by
    obtain ⟨b, hb, he⟩ := hc a w hw ho
    rw [← he]
    exact traceOn_read hl isOpen_ball hb (hF _ hb.2.1) (hH _ hb.2.1) (hf _ hb.2.1)
  have he (a : Fin S.size) :
      (fun w => S.weight a a w * chartTrace hx S a v₁ v₂ w) =ᵐ[volume]
        (fun w => S.weight a a w * Plane.curl (β a) w) := by
    filter_upwards [no_origin] with w hw
    by_cases h : S.weight a a w = 0
    · simp only [h, zero_mul]
    have ht := S.weight_inner a (subset_tsupport _ h)
    have hd := ball_subset_closedBall (ball_subset_ball (S.disk a).small_lt.le ht)
    have ho (t) (he : (S.disk a).point w = (Y).prestable.marks t) : False :=
      hw ((S.patch a).isolated w hd t he)
    exact congrArg (S.weight a a w * ·) (hh a w ht ho).2.symm
  refine Eq.trans ?_ (PuncturedStokes.stokes S (fun a => β a)
    (fun a w hw ho => (hh a w hw ho).1)
    (fun a => (fourth_integrable_trace hx S a e₀ r₀).congr (he a)) r hp
    (fun a l w => trace_compatible flow hx S a v₁ v₂ F H f hl hc hH hf (z := w) l))
  exact Finset.sum_congr rfl fun a _ => integral_congr_ae (he a)

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
