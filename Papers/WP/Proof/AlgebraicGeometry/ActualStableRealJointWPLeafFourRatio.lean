import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafTotal

/-! A jointly holomorphic nonzero multiplier for the upper and lower metrics. -/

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

theorem fourth_ratio (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r) :
    ∀ᶠ p in 𝓝 (x, z), (∀ᶠ q in 𝓝 p, offSection hx S k q) →
      ∃ c : B → ℂ, AnalyticAt ℂ c p ∧ c p ≠ 0 ∧
        ∀ᶠ q in 𝓝 p, leafWeight fourMetric hx S k q =
          Real.log (Complex.normSq (c q) / (2 * Real.exp (leafLog fourMetric hx S k q))) := by
  have hr' := S.regular_slices R₄ hx D₄ (atlas h₄) (atlas h₅)
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have ht := (D).observes_near R₄ hx D₄ (atlas h₄) (atlas h₅) hd
  have hl := ((D).sheet_near R₄ hx D₄ (atlas h₄) (atlas h₅) hd).1
  have hy := continuous_fst.tendsto (x, z)
  filter_upwards [(hy.eventually hr').eventually_nhds,
    (hy.eventually (Patch.smooth_near hx inferInstance)).eventually_nhds,
    ((continuous_snd.tendsto (x, z)).eventually (isOpen_ball.eventually_mem hz)).eventually_nhds,
    ht.eventually_nhds, hl.eventually_analyticAt] with p hp hp' hs ht' hl' ho
  let _ := hp'.self_of_nhds.2
  have hv := observed_valid ht'.self_of_nhds ho.self_of_nhds
  obtain ⟨u, hu, hu'⟩ := five_affine (D).i hv (3 : Fin 5) (by decide)
  obtain ⟨f, hf, hf'⟩ := five_analytic (D).i _ hv
  let a := u ∘ (L)
  let c := fun q : B => fderiv ℂ a q (ver (Model d₄) 1) / (f ((L) q) * (a q - 1))
  have ha : AnalyticAt ℂ a p := hu.comp hl'
  have hc : AnalyticAt ℂ c p := by
    have hj := ((ContinuousLinearMap.apply ℂ ℂ (ver (Model d₄) 1)).analyticAt _).comp ha.fderiv
    refine hj.div ((hf.comp hl').mul (ha.sub analyticAt_const)) (mul_ne_zero ?_ ?_)
    · obtain ⟨_, he⟩ := hf'.self_of_nhds
      exact he ▸ fiveScale_ne _ _
    obtain ⟨_, he⟩ := hu'.self_of_nhds
    exact sub_ne_zero.mpr (fourth_ne_one he)
  have he : ∀ᶠ q in 𝓝 p, fourMetric.normSq (D).i ((L) q) =
      Complex.normSq (c q) / (2 * Real.exp (leafLog fourMetric hx S k q)) := by
    filter_upwards [hp, hp', hs, ht'.eventually_nhds, hl'.eventually_analyticAt,
      ho.eventually_nhds, ha.eventually_analyticAt, (hl'.continuousAt.eventually
        hu').eventually_nhds,
      hl'.continuousAt.eventually hf'] with q hq hq' hs' htq hlq ho' haq huq hfq
    let _ := hq'.2
    let m := fun w : ℂ => (q.1, w)
    have hm : AnalyticAt ℂ m q.2 := analyticAt_const.prod analyticAt_id
    have hm' : HasDerivAt m (0, 1) q.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    have hh := fourth_square hx S k hq'.1 hq hs' hlq htq ho'
      (show AnalyticAt ℂ (a ∘ m) q.2 from haq.comp hm) (hm.continuousAt.eventually huq) hfq
    rw [(haq.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hm').deriv] at hh
    exact hh
  refine ⟨c, hc, ?_, he.mono (fun _ h => congrArg Real.log h)⟩
  have hm := fourMetric.positive _ _ hv
  rw [he.self_of_nhds] at hm
  intro h
  rw [h, map_zero, zero_div] at hm
  exact lt_irrefl _ hm

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
