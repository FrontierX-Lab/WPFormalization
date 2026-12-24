import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureManyPrimitive
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralFourOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureFibreTrace
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueOverlap

/-! Compatibility of trace one-forms for arbitrary pairs of real directions. -/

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

def chartTrace (z : ℂ) : ℝ :=
  traceWedge (deformation J₄ φ₄ e₀ (c₄ u, z)) (deformation J₄ φ₄ r₀ (c₄ u, z))

def TraceCharts : Prop :=
  ∀ a w, w ∈ ball (0 : ℂ) (S.disk a).small.r →
    (∀ t, (S.disk a).point w ≠ (Y).prestable.marks t) →
      ∃ b, Surface.Sphere.Lift.Branch 𝔻 pr₀ (pm a) b w ∧
        traceWedge (fderiv ℝ (F ∘ b) w) (fderiv ℝ (H ∘ b) w) = chartTrace hx S a v₁ v₂ w

theorem trace_compatible
    (hl : liftsForm 𝔻 pr₀ F H f) (hc : TraceCharts flow hx S v₁ v₂ F H)
    (hH : ∀ w ∈ 𝔻, ContDiffAt ℝ ∞ H w) (hf : ∀ w ∈ 𝔻, ContDiffAt ℝ ∞ f w)
    (l : Fin S.size) (hz : z ∈ (τ k l).source)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) :
    (β k) z = ((β l) ((τ k l) z)).comp (fderiv ℝ (τ k l) z) := by
  have ha : AnalyticAt ℂ (τ k l) z :=
    (S.disk k).small.transfer_analytic (S.disk l).small hz
  have he : (pm k) =ᶠ[𝓝 z] (pm l) ∘ (τ k l) := by
    filter_upwards [(τ k l).open_source.eventually_mem hz] with w hw
    apply Surface.ext
    rw [Function.comp_apply, param_point h₄ _ (ball_subset_ball (S.disk k).small_lt.le hw.1),
      param_point h₄ _ (ball_subset_ball (S.disk l).small_lt.le ((τ k l).map_source hw).1)]
    exact ((S.disk k).small.moves (S.disk l).small hw).2
  obtain ⟨b, hb, _⟩ := hc l _ ((τ k l).map_source hz).1 (fourth_on_overlap hx S k l hz ho)
  exact traceOn_pull hl ha he hb (hH _ hb.2.1) (hf _ hb.2.1)

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
