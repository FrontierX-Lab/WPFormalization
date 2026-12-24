import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralFourOverlap


/-! The relative Hessian of the marked genus-zero weight pulls back on punctured overlaps. -/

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
variable {qₙ : ℕ}
local notation "h₄" => (Surface.Sphere.Universal.stable_count qₙ)
local notation "h₅" => stable_succ h₄
local notation "N₄" => (markedSphereMetric h₄)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 (qₙ + 3)
local notation "d₅" => WP.dimension 0 ((qₙ + 3) + 1)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (Surface.Sphere.Universal.stable_count qₙ))}
    {x y : Model (WP.dimension 0 (qₙ + 3))}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains (Surface.Sphere.Universal.stable_count qₙ) i).coordinates.domain)
    [Smooth ((domains (Surface.Sphere.Universal.stable_count qₙ)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (Surface.Sphere.Universal.stable_count qₙ)) ((domains
      (Surface.Sphere.Universal.stable_count qₙ)).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog N₄ hx S k
local notation "w₄" => leafWeight N₄ hx S k


variable (l : Fin S.size)
local notation "χ₄" => S.familyCover R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "T₄" => Relative.Cover.change (χ₄) k l
local notation "F₄" => Relative.Change.F (T₄)
local notation "L₁" => Patch.sheet (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H₁" => Patch.familyPoint (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "w₁" => leafWeight N₄ hx S l
local notation "φ₁" => leafLog N₄ hx S l


theorem fourth_overlap_weight (hz : z ∈ (T₄).coord.source)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) :
    ∃ c : B → ℂ, AnalyticAt ℂ c (x, z) ∧ c (x, z) ≠ 0 ∧
      ∀ᶠ p in 𝓝 (x, z), w₄ p + Real.log (Complex.normSq (c p)) = w₁ ((F₄) p) := by
  obtain ⟨hf, hv, hp⟩ := fourth_sheet hx S k hz.1 ho
  obtain ⟨a, ha, hb, hc, hd⟩ := fourth_overlap hx S k l hz ho
  let χ := (Pieces.line (comparisons h₅) 0).changeFrame a
  have hχ : AnalyticAt ℂ χ ((L) (x, z)) := change_holomorphic (comparisons h₅) 0 a _ hc
  have hn : χ ((L) (x, z)) ≠ 0 := (Pieces.line (comparisons h₅) 0).nonzero a _ hc
  refine ⟨fun p => (χ ((L) p))⁻¹, (hχ.comp hf).inv hn, inv_ne_zero hn, ?_⟩
  filter_upwards [hd, hf.continuousAt.eventually (a.branch.change.open_source.eventually_mem hc),
    hf.continuousAt.eventually ((valid_open h₅ (D).i).eventually_mem hv)] with y hq hm hk
  change a.branch.change ((L) y) = (L₁) ((F₄) y) at hq
  rw [← ha] at hk
  have hs := square_compatible h₄ U₄ a _ hm hk
  have hi := (Complex.normSq_pos.mpr ((Pieces.line (comparisons h₅) 0).nonzero a _ hm)).ne'
  have hn : hyperbolicSquare h₄ U₄ a.j (a.branch.change ((L) y)) ≠ 0 := by
    have h' : 0 < hyperbolicSquare h₄ U₄ a.i ((L) y) := (N₄).positive a.i _ hk
    intro hh
    rw [hs, hh, mul_zero] at h'
    exact lt_irrefl 0 h'
  change Real.log (hyperbolicSquare h₄ U₄ (D).i ((L) y)) + _ =
    Real.log (hyperbolicSquare h₄ U₄ (S.patch l).i ((L₁) ((F₄) y)))
  rw [← ha, ← hb, ← hq, hs]
  change Real.log (Complex.normSq (χ ((L) y)) *
    hyperbolicSquare h₄ U₄ a.j (a.branch.change ((L) y))) + _ = _
  have hχ' : Complex.normSq (χ ((L) y)) ≠ 0 := hi
  rw [Real.log_mul hχ' hn, map_inv₀, Real.log_inv]
  ring

theorem fourth_total_pull (hz : z ∈ (T₄).coord.source)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (u v : B) :
    hessian K w₄ u v (x, z) =
      hessian K w₁ (fderiv ℝ (F₄) (x, z) u) (fderiv ℝ (F₄) (x, z) v) ((F₄) (x, z)) := by
  obtain ⟨hf, hv, _⟩ := fourth_sheet hx S k hz.1 ho
  have hg := fourth_sheet hx S l ((T₄).coord.map_source hz).1
    (fourth_on_overlap hx S k l hz ho)
  rw [← (T₄).fibre z hz] at hg
  obtain ⟨a, ha, he⟩ := extend_germ (leaf_weight_smooth N₄ hx S k hf hv)
  obtain ⟨b, hb, hh⟩ := extend_germ (leaf_weight_smooth N₄ hx S l hg.1 hg.2.1)
  obtain ⟨c, hc, hn, h⟩ := fourth_overlap_weight hx S k l hz ho
  have hd := (T₄).smooth z hz
  have hG : Physical.Liouville.Gauge K a b (F₄) (x, z) := by
    apply gauge_of_unit hc hn
    filter_upwards [he, hd.self_of_nhds.continuousAt.eventually hh, h] with p hp hp' hq
    rw [hp, show b ((F₄) p) = _ from hp', hq]
  rw [← total_germ he, ← total_germ hh]
  exact gauge_pull hG ha hb hd ((T₄).linear z hz) u v

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
