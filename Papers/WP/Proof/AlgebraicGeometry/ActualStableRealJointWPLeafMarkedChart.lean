import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafMarkedValue


/-! Metric and position on the ordinary leaf in the relative affine coordinate. -/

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

theorem fourth_affine_chart (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ j, (S.disk k).point z ≠ (Y).prestable.marks j) :
    ∃ a : B → ℂ, AnalyticAt ℂ a (x, z) ∧
      (∀ᶠ w in 𝓝 z, parametrization h₄ (S.disk k) w = loc h₄ (Y) false (a (x, w))) ∧
      ∀ᶠ p in 𝓝 (x, z), ∃ _ : Smooth (G₄ p).prestable.projection,
        ReadsArea (develop h₄ U₄ (G₄ p) ∘ loc h₄ (G₄ p) false ∘ fibreMap a p) p.2 (φ₄ p) := by
  have hr' := S.regular_slices R₄ hx D₄ (atlas h₄) (atlas h₅)
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have ht := (D).observes_near R₄ hx D₄ (atlas h₄) (atlas h₅) hd
  have hl := ((D).sheet_near R₄ hx D₄ (atlas h₄) (atlas h₅) hd).1
  have he : ∀ᶠ p in 𝓝 (x, z), offSection hx S k p :=
    eventually_all.mpr fun t => S.avoids_mark R₄ hx D₄ (atlas h₄) (atlas h₅) k hd t (ho t)
  have hv := observed_valid ht.self_of_nhds he.self_of_nhds
  obtain ⟨u, hu, hu'⟩ := five_affine (D).i hv (3 : Fin 5) (by decide)
  let a := fun p : B => (u ((L) p))⁻¹
  have hu₀ := hl.continuousAt.eventually hu'
  have hi : Tendsto (fun w => (x, w)) (𝓝 z) (𝓝 (x, z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hp : ∀ᶠ w in 𝓝 z, u ((L) (x, w)) ≠ 0 ∧
      parametrization h₄ (S.disk k) w = loc h₄ (Y) false (a (x, w)) := by
    filter_upwards [hi.eventually ht, hi.eventually he, hi.eventually hu₀,
      isOpen_ball.eventually_mem hz] with w hw he' hu₁ hw'
    have hw₁ := ball_subset_ball (S.disk k).small_lt.le hw'
    have hF := (D).family_at R₄ hx D₄ (atlas h₄) (atlas h₅) (ball_subset_closedBall hw₁)
    have hm := fourth_point hx S k (S.disk k) hw he' hw₁ hF hu₁
    rw [← param_point h₄ (S.disk k) hw₁] at hm
    refine moves_position hm ?_
    intro j hj
    apply he' j
    rw [hF, ← param_point h₄ (S.disk k) hw₁, hj]
    exact pullback.lift_fst _ _ _
  refine ⟨a, (hu.comp hl).inv hp.self_of_nhds.1, hp.mono fun _ h => h.2, ?_⟩
  have hy := continuous_fst.tendsto (x, z)
  filter_upwards [hy.eventually hr', hy.eventually (Patch.smooth_near hx inferInstance),
    (continuous_snd.tendsto (x, z)).eventually (isOpen_ball.eventually_mem hz),
    ht.eventually_nhds, he.eventually_nhds, hl.eventually_analyticAt, hu₀.eventually_nhds]
    with q hq hy' hs ht' he' hl' hu₁
  let _ := hy'.2
  have hq' : Tendsto (fun w => (q.1, w)) (𝓝 q.2) (𝓝 q) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ⟨hy'.2, fourth_affine_value hx S k hy'.1 hq hs hl' ht' he' (u := fun w =>
    u ((L) (q.1, w))) (hq'.eventually hu₁)⟩


end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
