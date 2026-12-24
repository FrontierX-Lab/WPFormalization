import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspIntegralRadius

/-! The moving marked section and its metric identity for an arbitrary smooth hyperbolic source. -/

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

open Physical.Liouville.Puncture
local notation "o" => (x, (0 : ℂ))

theorem native_section_disk
    (hN : ∀ b t, t ∈ valid hr₁ b → N.normSq b t = hyperbolicSquare hr U b t)
    (μ : SourceMetric hr)
    (t : Fin n) (σ : Model d₀ → ℂ) (ha : AnalyticAt ℂ σ x) (hz : σ x = 0)
    (he : ∀ᶠ y in 𝓝 x, (H) (y, σ y) = (coords).point y ≫ (oldMark) t)
    (ho : ∀ᶠ p in 𝓝 (o), p.2 ≠ σ p.1 → offSection hx S k p) :
    ∃ (T : ℝ) (f : B → ℝ), 0 < T ∧
      let u := centredLog N hx S k σ
      Regular x T T u ∧ (∀ y ∈ ball x T, CompleteDisk T (fun w => u (y, w))) ∧
      (∀ p ∈ closedBall (o) T, ContDiffAt ℝ ∞ f p) ∧
      (∀ p ∈ closedBall (o) T, p.2 ≠ 0 →
        centredRatio N hx S k σ μ =ᶠ[𝓝 p] verticalLog u + f) := by
  let u := centredLog N hx S k σ
  have hc := centred_cusp N U hx S k σ ha hz ho hN t he
  have hd := centred_metric N U hx S k σ ha hz ho hN
  obtain ⟨f, hf⟩ := centred_ratio N U hx S k σ ha hz ho μ hN t he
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
