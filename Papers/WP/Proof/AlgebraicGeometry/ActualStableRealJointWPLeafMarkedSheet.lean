import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafMarkedChart


/-! A noncritical holomorphic change from a leaf disk to the physical affine sheet. -/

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
variable {i : Index (families h₄)} {x y : Model d₄}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains h₄ i).coordinates.domain)
    [Smooth ((domains h₄).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget h₄) ((domains h₄).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog fourMetric hx S k
local notation "w₄" => leafWeight fourMetric hx S k


open Physical.Holonomy.Goldman.Periods.Filling
local notation "G₄" p:max => Pieces.curve (domains h₄) i (Prod.fst p)

theorem fourth_affine_sheet (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ j, (S.disk k).point z ≠ (Y).prestable.marks j)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hn : deriv g 0 ≠ 0)
    (he : parametrization h₄ (S.disk k) z = loc h₄ (Y) false (g 0)) :
    ∃ b : B → ℂ, AnalyticAt ℂ b (x, z) ∧ b (x, z) = 0 ∧
      deriv (fibreMap b (x, z)) z ≠ 0 ∧
      ∀ᶠ p in 𝓝 (x, z), ∃ _ : Smooth (G₄ p).prestable.projection,
        ReadsArea (develop h₄ U₄ (G₄ p) ∘ loc h₄ (G₄ p) false ∘ g ∘ fibreMap b p) p.2
          (φ₄ p) := by
  obtain ⟨a, ha, hh, h⟩ := fourth_affine_chart hx S k hz ho
  have h₀ := loc_injective h₄ (Y) false (hh.self_of_nhds.symm.trans he)
  let l := HasStrictDerivAt.localInverse g (deriv g 0) 0 hg.hasStrictDerivAt hn
  have hl : AnalyticAt ℂ l (g 0) := hg.analyticAt_localInverse hn
  have hl₀ : l (g 0) = 0 := (hg.hasStrictDerivAt.eventually_left_inverse hn).self_of_nhds
  have hl' : ∀ᶠ w in 𝓝 (g 0), g (l w) = w := hg.hasStrictDerivAt.eventually_right_inverse hn
  rw [← h₀] at hl hl₀ hl'
  let b := l ∘ a
  have hb : AnalyticAt ℂ b (x, z) := hl.comp ha
  have h₁ : ∀ᶠ p in 𝓝 (x, z), g (b p) = a p := ha.continuousAt.eventually hl'
  refine ⟨b, hb, hl₀, ?_, ?_⟩
  · have ht : Tendsto (fun w => (x, w)) (𝓝 z) (𝓝 (x, z)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have h₂ : ∀ᶠ w in 𝓝 z, w ∈ ball (0 : ℂ) (S.disk k).r ∧
        parametrization h₄ (S.disk k) w = loc h₄ (Y) false (g (b (x, w))) := by
      filter_upwards [isOpen_ball.eventually_mem
        (ball_subset_ball (S.disk k).small_lt.le hz), hh, ht.eventually h₁] with w hw hw' hw''
      exact ⟨hw, hw'.trans (congrArg (loc h₄ (Y) false) hw''.symm)⟩
    have hb' : AnalyticAt ℂ (fibreMap b (x, z)) z := hb.comp (analyticAt_const.prod analyticAt_id)
    refine Uniformization.deriv_ne_zero_of_injOn hb' h₂ ?_
    intro s hs t ht' he'
    exact (localEquiv h₄ (S.disk k)).symm.injOn hs.1 ht'.1
      (hs.2.trans ((congrArg (loc h₄ (Y) false ∘ g) he').trans ht'.2.symm))
  filter_upwards [h, h₁.eventually_nhds] with p hp hu
  obtain ⟨hs, c, hc, hc'⟩ := hp
  have ht : Tendsto (fun w => (p.1, w)) (𝓝 p.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨hs, c, hc, ?_⟩
  filter_upwards [hc', ht.eventually hu] with w hw hw'
  change g (b (p.1, w)) = a (p.1, w) at hw'
  simpa only [Function.comp_apply, fibreMap, hw'] using hw


end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
