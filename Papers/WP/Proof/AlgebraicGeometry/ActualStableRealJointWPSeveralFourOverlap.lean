import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralFourDifferential


/-! The two total charts on a moving overlap observe isomorphic pointed fibres. -/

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


theorem fourth_on_overlap (hz : z ∈ (T₄).coord.source)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) :
    ∀ t, (S.disk l).point ((T₄).coord z) ≠ (Y).prestable.marks t := by
  have he : (S.disk k).point z = (S.disk l).point ((T₄).coord z) :=
    ((S.disk k).small.moves (S.disk l).small hz).2
  rw [← he]
  exact ho

theorem fourth_sheet (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) :
    AnalyticAt ℂ (L) (x, z) ∧ (L) (x, z) ∈ valid h₅ (D).i ∧
      ∀ᶠ p in 𝓝 (x, z), Patch.observes (j := i) (forget h₄) (D).i ((L) p) p.1 ((H) p) := by
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have he : ∀ᶠ p in 𝓝 (x, z), offSection hx S k p :=
    eventually_all.mpr fun t => S.avoids_mark R₄ hx D₄ (atlas h₄) (atlas h₅) k hd t (ho t)
  have hp := (D).observes_near R₄ hx D₄ (atlas h₄) (atlas h₅) hd
  exact ⟨((D).sheet_near R₄ hx D₄ (atlas h₄) (atlas h₅) hd).1,
    observed_valid hp.self_of_nhds he.self_of_nhds, hp⟩

theorem fourth_overlap (hz : z ∈ (T₄).coord.source)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) :
    ∃ a : Arrow (comparisons h₅), a.i = (D).i ∧ a.j = (S.patch l).i ∧
      (L) (x, z) ∈ a.branch.change.source ∧
      a.branch.change ∘ (L) =ᶠ[𝓝 (x, z)] (L₁) ∘ (F₄) := by
  obtain ⟨hf, hv, hp⟩ := fourth_sheet hx S k hz.1 ho
  have hg := fourth_sheet hx S l ((T₄).coord.map_source hz).1
    (fourth_on_overlap hx S k l hz ho)
  rw [← (T₄).fibre z hz] at hg
  have ht : AnalyticAt ℂ (F₄) (x, z) :=
    ((S.patch k).cross_overlap (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
      (System.Motion.expand k l hz).1).1
  have hq := S.family_position R₄ hx D₄ (atlas h₄) (atlas h₅) k l hz
  refine arrow_germ_total (comparisons h₅) hf (hg.1.comp ht) ?_ ?_ ?_
  · have h := hv.1
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h
  · have h := hg.2.1.1
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h
  filter_upwards [hp, ht.continuousAt.eventually hg.2.2, hq,
    (continuous_fst.tendsto (x, z)).eventually (Patch.smooth_near hx inferInstance)]
    with y hy hy' he hs
  change Patch.observes (j := i) (forget h₄) (S.patch l).i _ _ ((H₁) ((F₄) y)) at hy'
  rw [(T₄).fst, show (H₁) ((F₄) y) = (H) y from he] at hy'
  change Patch.observes (j := i) (forget h₄) (D).i ((L) y) y.1 ((H) y) at hy
  have hi := Patch.identified (j := i) (F := forget h₄) (p := y.1) hs.2 hy hy'
  exact hi

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
