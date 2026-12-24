import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspIntegralRadius

/-! A common disk retaining the actual moving section and its full metric identity. -/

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


open Physical.Liouville.Puncture
local notation "Z" => (ver (Model d₄) 1, ver (Model d₄) Complex.I)
local notation "o" => (x, (0 : ℂ))

theorem fourth_section_disk (μ : SourceMetric h₄)
    (t : Fin 4) (σ : Model d₄ → ℂ) (ha : AnalyticAt ℂ σ x) (hz : σ x = 0)
    (he : ∀ᶠ y in 𝓝 x, (H) (y, σ y) = (coords).point y ≫ (oldMark) t)
    (ho : ∀ᶠ p in 𝓝 (o), p.2 ≠ σ p.1 → offSection hx S k p) :
    ∃ (T : ℝ) (f : B → ℝ), 0 < T ∧
      let u := centredLog fourMetric hx S k σ
      Regular x T T u ∧ (∀ y ∈ ball x T, CompleteDisk T (fun w => u (y, w))) ∧
      (∀ p ∈ closedBall (o) T, ContDiffAt ℝ ∞ f p) ∧
      (∀ p ∈ closedBall (o) T, p.2 ≠ 0 →
        centredRatio fourMetric hx S k σ μ =ᶠ[𝓝 p] verticalLog u + f) := by
  let u := centredLog fourMetric hx S k σ
  have hc := centred_cusp fourMetric U₄ hx S k σ ha hz ho (fun _ _ _ => rfl) t he
  have hd := centred_metric fourMetric U₄ hx S k σ ha hz ho (fun _ _ _ => rfl)
  obtain ⟨f, hf⟩ := centred_ratio fourMetric U₄ hx S k σ ha hz ho μ (fun _ _ _ => rfl) t he
  have h : ∀ᶠ p in 𝓝 (o), p.2 ≠ 0 →
      ContDiffAt ℝ ∞ u p ∧ Equation Z (asComplex u) p := by
    filter_upwards [hd.eventually_nhds] with p hp hn
    have hi : ∀ᶠ q in 𝓝 p, q.2 ≠ 0 :=
      (continuous_snd.tendsto p).eventually (eventually_ne_nhds hn)
    have hs := hi.mp hp
    have ht := hs.mono fun _ h => h.1
    refine ⟨ht.self_of_nhds, ht.mono fun _ h => asComplex_smooth h, Eventually.of_forall
      (fun _ => Complex.conj_ofReal _), ?_⟩
    filter_upwards [ht.eventually_nhds, hs] with y hy hy'
    exact frozen_identity hy hy'.2.choose_spec
  obtain ⟨R, hR, hu, hD⟩ := cusp_radii (u := u) hc h
  obtain ⟨T, hT, hF⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hf.eventually_nhds
  obtain ⟨hu', hD'⟩ := closed_radii (min_le_left R T) hu hD
  have hh := fun p (hp : p ∈ closedBall (o) (min R T)) =>
    hF (closedBall_subset_closedBall (min_le_right _ _) hp)
  refine ⟨min R T, f, lt_min hR hT, hu', hD', fun p hp => (hh p hp).self_of_nhds.1, ?_⟩
  intro p hp hn
  filter_upwards [hh p hp, (continuous_snd.tendsto p).eventually (eventually_ne_nhds hn)]
    with q hq hq'
  exact hq.2 hq'

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
