import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafVerticalNative

/-! Read a smooth hyperbolic source in coordinates centered at a moving mark. -/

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

open WP.Geometry.Prestable Physical.Boundary Surface Forget.Fibre Physical.Liouville
  Moving.FibreIntegral Metric

local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)
local notation "Q₁" => domains hr₁

variable {hr} (N : InteriorSource hr) (U : UniformizesCurves hr)
    {i : Index (families hr)} {x y : Model (WP.dimension g n)}
local notation "Y" => Pieces.curve (domains hr) i x
local notation "Y'" => Pieces.curve (domains hr) i y
local notation "B" => Model d₀ × ℂ
local notation "coords" => FramedChart.coordinates (domains hr i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains hr) i)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
local notation "Z" => (ver (Model d₀) 1, ver (Model d₀) Complex.I)
variable (hx : x ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget hr) ((domains hr).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₀ hx D₀ (atlas hr) (atlas hr₁)
local notation "H" => Patch.familyPoint (D) R₀ hx D₀ (atlas hr) (atlas hr₁)

variable (μ : SourceMetric hr) (σ : Model (WP.dimension g n) → ℂ)
local notation "a₀" => ver (Model d₀) 1
local notation "b₀" => ver (Model d₀) Complex.I
local notation "F" => fun p : B => (Prod.fst p, σ (Prod.fst p) + Prod.snd p)
local notation "W" => fun p : B =>
  readMetric μ (Patch.i (D)) (L) ((F) p) a₀ b₀
local notation "A" => sliceKernel μ N (Patch.i (D)) (L)
local notation "o" => (x, (0 : ℂ))

theorem native_sheet_smooth (ha : AnalyticAt ℂ σ x) (hz : σ x = 0) :
    ∀ᶠ p in 𝓝 (o), ContDiffAt ℝ ∞ (W) p := by
  have hf : AnalyticAt ℂ (F) (o) :=
    analyticAt_fst.prod ((ha.comp analyticAt_fst).add analyticAt_snd)
  have ht : Tendsto (F) (𝓝 (o)) (𝓝 (o)) := by
    simpa only [hz, add_zero] using hf.continuousAt.tendsto
  have h₀ : (0 : ℂ) ∈ closedBall 0 (S.disk k).r := mem_closedBall_self (S.disk k).pos.le
  obtain ⟨hl, hp⟩ := (D).sheet_near R₀ hx D₀ (atlas hr) (atlas hr₁) h₀
  let g' := logMetric μ (D).i ∘ (L)
  have h : ∀ᶠ q in 𝓝 (o), ContDiffAt ℝ ∞ g' q := by
    filter_upwards [hl.eventually_analyticAt, hp] with q hq hq'
    exact (log_smooth μ hq'.1).comp q (hq.contDiffAt.restrict_scalars ℝ)
  have he : ∀ᶠ q in 𝓝 (o), hessian (prodJ (Hermitian.J d₀)) g' a₀ b₀ q =
      readMetric μ (D).i (L) q a₀ b₀ := by
    filter_upwards [hl.eventually_analyticAt, hp, h] with q hq hq' hg
    exact read_as_hessian μ hq hq'.1 hg EventuallyEq.rfl _ _
  filter_upwards [hf.eventually_analyticAt, ht.eventually h, ht.eventually he.eventually_nhds]
    with p hs hg he'
  have hh := (vertical_smooth_hessian hg).comp p (hs.contDiffAt.restrict_scalars ℝ)
  apply hh.congr_of_eventuallyEq
  filter_upwards [hs.continuousAt.eventually he'] with q hq
  exact hq.symm

theorem native_shifted_kernel
    (hN : ∀ b t, t ∈ valid hr₁ b → N.normSq b t = hyperbolicSquare hr U b t)
    (ha : AnalyticAt ℂ σ x) (hz : σ x = 0)
    (ho : ∀ᶠ p in 𝓝 (o), p.2 ≠ σ p.1 → offSection hx S k p) :
    ∀ᶠ p in 𝓝 (o), p.2 ≠ 0 →
      (A) ((F) p) = centredRatio N hx S k σ μ p *
        ((W) p + Real.exp (centredLog N hx S k σ p) / π) := by
  have hf : AnalyticAt ℂ (F) (o) :=
    analyticAt_fst.prod ((ha.comp analyticAt_fst).add analyticAt_snd)
  have ht : Tendsto (F) (𝓝 (o)) (𝓝 (o)) := by
    simpa only [hz, add_zero] using hf.continuousAt.tendsto
  have h₀ : (0 : ℂ) ∈ ball 0 (S.disk k).small.r := mem_ball_self (S.disk k).small.pos
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le h₀)
  have he := (D).observes_near R₀ hx D₀ (atlas hr) (atlas hr₁) hd
  have hl := ((D).sheet_near R₀ hx D₀ (atlas hr) (atlas hr₁) hd).1
  have hu := leaf_regular N U hx S k hN h₀
  filter_upwards [ht.eventually he, ht.eventually hl.eventually_analyticAt, ht.eventually ho,
    ht.eventually hu, (continuous_fst.tendsto (o)).eventually (Patch.smooth_near hx
      inferInstance)] with p hp hp' ho' hu' hs hn
  let _ := hs.2
  have h : offSection hx S k ((F) p) :=
    ho' fun h => hn (add_left_cancel (h.trans (add_zero _).symm))
  have hv := observed_valid hp h
  let f := fun w => Real.log (N.normSq (D).i w)
  have hw : ∀ᶠ q in 𝓝 ((L) ((F) p)), ContDiffAt ℝ ∞ f q := by
    filter_upwards [(valid_open hr₁ (D).i).eventually_mem hv] with q hq
    exact ((N.smooth (D).i).contDiffAt ((valid_open hr₁ _).mem_nhds hq)).log
      (N.positive _ _ hq).ne'
  rw [centredLog, ite_eq_right hn]
  exact congrArg (fun a => centredRatio N hx S k σ μ p * ((W) p + a))
    (vertical_pull_native hp' hw (hu' h).2)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
