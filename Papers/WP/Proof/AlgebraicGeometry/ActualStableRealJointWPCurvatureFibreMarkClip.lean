import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureFibreClipped
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceMovingClip

/-! Every moving section admits compatible cutoff functions at all sufficiently large indices. -/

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
variable {i : Index (families (stable_count qₙ))}
    {x y : Model (WP.dimension 0 (qₙ + 3))}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains (stable_count qₙ) i).coordinates.domain)
    [Smooth ((domains (stable_count qₙ)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (stable_count qₙ)) ((domains (stable_count qₙ)).curve i x))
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
local notation "φ₄" => leafLog (markedSphereMetric h₄) hx S k
local notation "w₄" => leafWeight (markedSphereMetric h₄) hx S k


variable (l : Fin S.size)
local notation "χ₄" => S.familyCover R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "T₄" => Relative.Cover.change (χ₄) k l
local notation "F₄" => Relative.Change.F (T₄)
local notation "L₁" => Patch.sheet (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H₁" => Patch.familyPoint (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "w₁" => leafWeight (markedSphereMetric h₄) hx S l
local notation "φ₁" => leafLog (markedSphereMetric h₄) hx S l
omit [Smooth ((domains (stable_count qₙ)).curve i x).prestable.projection] in
theorem moving_mark_clip (t : Fin (qₙ + 3)) (hm : (S.disk k).point 0 = (Y).prestable.marks t)
    {σ : Model d₄ → ℂ} (ha : AnalyticAt ℂ σ x) (hz : σ x = 0) :
    ∀ᶠ n in atTop, MarkClip S k (Slice.mask σ n) := by
  obtain ⟨s, hs, h⟩ := Metric.mem_nhds_iff.mp (mark_alone S k t hm)
  filter_upwards [Slice.mask_one ha.continuousAt hz (r := (S.disk k).r) hs] with n hn
  refine ⟨?_, fun _ _ => Slice.mask_zero ha.continuousAt hz n, ?_⟩
  · intro z _
    filter_upwards [(continuous_fst.tendsto (x, z)).eventually
      ha.eventually_analyticAt] with p hp
    have hd : ContDiffAt ℝ ∞ σ p.1 := hp.contDiffAt.restrict_scalars ℝ
    exact (Puncture.annulus_smooth (a := (n : ℝ) + 1) (by positivity)).contDiffAt.comp p
      (contDiffAt_snd.sub (hd.comp p contDiffAt_fst))
  intro l hl z h'
  exact hn z (ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le h'.1))
    (fun h₀ => h h₀ l hl.symm h')

omit [Smooth ((domains (stable_count qₙ)).curve i x).prestable.projection] in
theorem ordinary_mark_clip (hm : ∀ t, (S.disk k).point 0 ≠ (Y).prestable.marks t) :
    MarkClip S k 1 :=
  ⟨fun _ _ => Eventually.of_forall fun _ => contDiffAt_const,
    fun t ht => (hm t ht).elim, fun _ _ _ _ => EventuallyEq.rfl⟩

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
