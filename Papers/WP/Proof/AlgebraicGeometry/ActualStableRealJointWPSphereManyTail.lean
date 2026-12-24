import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyLog
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralQuadraticBound
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyCuspLift

/-! The actual equivariant primitive has an exponentially decaying derivative on cusp strips. -/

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

include hx in
theorem lift_trace_growth (t : Fin (qₙ + 3)) (ht : (S.disk k).point 0 = (Y).prestable.marks t)
    (b : ℂ → ℂ) (τ : ℂ → ℍ) (T : SL(2, ℝ)) (R H : ℝ) (hH : 0 < H)
    (h₁ : ∀ v : ℂ, v.re < R → AnalyticAt ℂ b v ∧ b v ∈ 𝔻₀ ∧
      flow.projection (b v) = parametrization h₄ (S.disk k) (Complex.exp v) ∧
      diskLift flow.b.toSL2R (b v) = T • τ v)
    (h₂ : ∀ v : ℂ, v.re < R → -π ≤ v.im → v.im ≤ π →
      1 ≤ (τ v).im ∧ ‖(τ v : ℂ)‖ ≤ H * (1 + |v.re|)) (s : V₄) :
    ∃ C : ℝ, 0 < C ∧ ∃ R' : ℝ, ∀ v : ℂ, v.re < R' → -π ≤ v.im → v.im ≤ π →
      ∀ d : ℂ, ‖d‖ ≤ 1 → ‖fderiv ℝ (flow.Z h s ∘ b) v d‖ ≤
        C * (1 + |v.re|) ^ 3 * Real.exp v.re := by
  obtain ⟨M, hM, hm⟩ := flow.Z_model h T
  obtain ⟨L, hL, hl⟩ := fourth_trace_growth hx S k t ht (c₄ s)
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hl)
  let δ := min r (S.disk k).small.r
  have hδ : 0 < δ := lt_min hr (S.disk k).small.pos
  refine ⟨M * (1 + H) ^ 2 * L, by positivity, min R (Real.log δ), ?_⟩
  intro v hv hv₁ hv₂ d hd
  obtain ⟨hv', h₀⟩ := lt_min_iff.mp hv
  obtain ⟨ha, hb, _, he⟩ := h₁ v hv'
  obtain ⟨hp, hq⟩ := h₂ v hv' hv₁ hv₂
  have hz : Complex.exp v ∈ ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, Complex.norm_exp]
    exact (Real.lt_log_iff_exp_lt hδ).mp h₀
  have hz₁ := ball_subset_ball (min_le_left r (S.disk k).small.r) hz
  have hz₂ := ball_subset_ball (min_le_right r (S.disk k).small.r) hz
  have hk := hr' (mem_ball.mp hz₁) (Complex.exp_ne_zero v)
  rw [Complex.norm_exp, Real.log_exp] at hk
  have hw : traceWedge (fderiv ℝ (flow.Z h s ∘ b) v)
      (fderiv ℝ (flow.Z h (Jv s) ∘ b) v) ≤ (Real.exp v.re * (L * (1 + |v.re|))) ^ 2 := by
    have hh : ∀ᶠ w in 𝓝 v, flow.projection (b w) =
        parametrization h₄ (S.disk k) (Complex.exp w) := by
      filter_upwards [Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hv')] with w hw
      exact (h₁ w hw).2.2.1
    rw [lift_trace_log flow h hx S k ha hb hh hz₂, mul_pow]
    exact mul_le_mul_of_nonneg_left hk (sq_nonneg _)
  refine (hm s b v (τ v) _ ha hb he hp (by positivity) hw d hd).trans ?_
  have ht' : 1 + ‖(τ v : ℂ)‖ ≤ (1 + H) * (1 + |v.re|) := by
    linarith [abs_nonneg v.re]
  calc
    _ ≤ M * ((1 + H) * (1 + |v.re|)) ^ 2 * (Real.exp v.re * (L * (1 + |v.re|))) := by
      gcongr
    _ = _ := by ring

local notation "P₄" => actualWPPeripheral 0 (qₙ + 3) h₄

include hx in
theorem lift_trace_tail (t : Fin (qₙ + 3)) (ht : (S.disk k).point 0 = (Y).prestable.marks t) :
    ∃ (b : ℂ → ℂ) (R : ℝ), (∀ v : ℂ, v.re < R →
      AnalyticAt ℂ b v ∧ b v ∈ 𝔻₀ ∧
      flow.projection (b v) = parametrization h₄ (S.disk k) (Complex.exp v) ∧
      b (v + 2 * (π : ℂ) * Complex.I) = flow.deck ((P₄).generator t) (b v)) ∧
      ∀ s : V₄, ∃ C : ℝ, 0 < C ∧ ∃ R' : ℝ, ∀ v : ℂ, v.re < R' → -π ≤ v.im → v.im ≤ π →
        ∀ d : ℂ, ‖d‖ ≤ 1 → ‖fderiv ℝ (flow.Z h s ∘ b) v d‖ ≤
          C * (1 + |v.re|) ^ 3 * Real.exp v.re := by
  obtain ⟨b, T, τ, R, H, hH, hτ⟩ := flow.cusp_lift (S.disk k) t ht
  refine ⟨b, R, ?_, ?_⟩
  · intro v hv
    obtain ⟨ha, hb, hp, he, _⟩ := hτ v hv
    exact ⟨ha, hb, hp, he⟩
  refine lift_trace_growth flow h hx S k t ht b τ T R H (zero_lt_one.trans hH) ?_ ?_
  · intro v hv
    obtain ⟨ha, hb, hp, _, he, _⟩ := hτ v hv
    exact ⟨ha, hb, hp, he⟩
  exact fun v hv => (hτ v hv).2.2.2.2.2

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
